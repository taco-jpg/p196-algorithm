
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function stableJSON(v) {
  if(Array.isArray(v)) return "["+v.map(stableJSON).join(",")+"]";
  if(v&&typeof v==="object") return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stableJSON(v[k])).join(",")+"}";
  return JSON.stringify(v);
}
function identical(a,b){return stableJSON(a)===stableJSON(b);}
function pyJSONGlobals(source){
  const matches=[...source.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)], out={};
  for(let i=0;i<matches.length;i++){
    const m=matches[i],end=i+1<matches.length?matches[i+1].index:source.length;
    try{out[m[1]]=JSON.parse(source.slice(m.index+m[0].length,end).trim());}catch(_){}
  }
  return out;
}
function topDef(source,name){
  const start=source.indexOf("def "+name+"(");
  if(start<0)throw Error("Missing function "+name);
  const ends=[source.indexOf("\ndef ",start+1),source.indexOf('\nif __name__ == "__main__":',start+1)].filter(x=>x>=0);
  return source.slice(start,ends.length?Math.min(...ends):source.length).trimEnd();
}
function pythonDelimiterSanity(source){
  const stack=[];let i=0,strings=0;
  while(i<source.length){
    const ch=source[i];
    if(ch==="#"){const n=source.indexOf("\n",i);i=n<0?source.length:n+1;continue;}
    if(ch==='"'||ch==="'"){
      const triple=source.slice(i,i+3)===ch.repeat(3),quote=ch.repeat(triple?3:1);
      i+=quote.length;let closed=false;
      while(i<source.length){
        if(source[i]==="\\"){i+=2;continue;}
        if(source.slice(i,i+quote.length)===quote){i+=quote.length;closed=true;strings++;break;}
        i++;
      }
      if(!closed)throw Error("Unclosed Python string");
      continue;
    }
    if("([{".includes(ch))stack.push(ch);
    else if(")]}".includes(ch)){
      const expected={")":"(","]":"[","}":"{"}[ch];
      if(stack.pop()!==expected)throw Error("Mismatched Python delimiter at "+i);
    }
    i++;
  }
  if(stack.length)throw Error("Unclosed Python delimiter");
  if(/^\t/m.test(source))throw Error("Tab indentation");
  return {strings,balanced_delimiters:true,python_ast_executed:false};
}
function verifyJournal(j){
 const records=[];
 for(const f of j.files){
  if(gitBlob(f.before)!==f.baseline_git_blob||gitBlob(f.after)!==f.selected_git_blob)throw Error("Journal endpoints "+f.filename);
  let s=f.before;
  for(const stage of f.stages){
   if(gitBlob(s)!==stage.before_git_blob)throw Error("Forward initial "+stage.name);
   for(const p of [...stage.spans].reverse()){
    if(s.slice(p.offset,p.offset+p.before.length)!==p.before)throw Error("Forward position "+stage.name);
    s=s.slice(0,p.offset)+p.after+s.slice(p.offset+p.before.length);
   }
   if(gitBlob(s)!==stage.after_git_blob)throw Error("Forward terminal "+stage.name);
  }
  if(s!==f.after)throw Error("Whole forward "+f.filename);
  for(const stage of [...f.stages].reverse()){
   if(gitBlob(s)!==stage.after_git_blob)throw Error("Inverse initial "+stage.name);
   for(const p of [...stage.spans].reverse()){
    const at=p.offset+stage.spans.filter(q=>q.offset<p.offset).reduce((n,q)=>n+q.after.length-q.before.length,0);
    if(s.slice(at,at+p.after.length)!==p.after)throw Error("Inverse position "+stage.name);
    s=s.slice(0,at)+p.before+s.slice(at+p.after.length);
   }
   if(gitBlob(s)!==stage.before_git_blob)throw Error("Inverse terminal "+stage.name);
  }
  if(s!==f.before)throw Error("Whole inverse "+f.filename);
  records.push({file:f.filename,stages:f.stages.length,positions:f.stages.reduce((n,x)=>n+x.spans.length,0),forward_exact:true,inverse_exact:true});
 }
 return records;
}
function pyExports(wrapper,targets){
 const out=new Set(["__file__","__name__",...[...wrapper.matchAll(/^(?:def )?([A-Za-z_]\w*)\s*(?:=|\()/gm)].map(m=>m[1])]);
 for(const match of wrapper.matchAll(/for _name in \(([\s\S]*?)\):/g)){
  for(const m of match[1].matchAll(/"([A-Za-z_]\w*)"/g))out.add(m[1]);
 }
 for(const name of Object.keys(targets))out.add(name);
 return out;
}
function refs(source,prefix){return [...new Set([...source.matchAll(new RegExp("\\b"+prefix+"\\.([A-Za-z_]\\w*)","g"))].map(m=>m[1]))].sort();}


function verifySavedReturnRecords(raw) {
 const data=JSON.parse(raw),queries=data.further_exploration_only;
 const lookup=(target,clock)=>{const rows=queries.filter(x=>x.clock===clock&&JSON.stringify(x.target)===JSON.stringify(target));if(rows.length!==1)throw Error("Exact saved query missing");return rows[0];};
 const physical=(r,target,clock)=>{
  if(r.q.length!==4||r.low.length!==5||r.high.length!==5||r.low[0]!==0||r.high[0]!==clock)return false;
  if(r.q.some(x=>!Number.isInteger(x)||x<0||x>18)||[...r.low,...r.high].some(x=>x!==0&&x!==1))return false;
  for(let i=0;i<4;i++){
   if(Math.floor((r.q[i]+r.low[i])/10)!==r.low[i+1]||Math.floor((r.q[i]+r.high[i+1])/10)!==r.high[i])return false;
   const out=clock===0?(r.q[i]+r.low[i])%10+(r.q[i]+r.high[i+1])%10:i===0?1+r.q[0]%10:(r.q[i]+r.low[i])%10+(r.q[i-1]+r.high[i])%10;
   if(out!==target[i])return false;
  }
  return true;
 };
 const head=r=>r.q[0]===10&&r.low[1]===1&&((r.q[1]===4&&r.low[2]===0&&r.high[1]===0)||(r.q[1]===13&&r.low[2]===1&&r.high[1]===1));
 const third=r=>(r.q[2]===5&&r.low[3]===0&&r.high[2]===0)||(r.q[2]===14&&r.low[3]===1&&r.high[2]===1);
 const split=(r,lo,hi)=>(r.q[3]===lo&&r.low[4]===0&&r.high[3]===0)||(r.q[3]===hi&&r.low[4]===1&&r.high[3]===1);
 const fourteen=r=>(r.q[2]===5&&r.low[3]===0&&r.high[2]===0&&r.q[3]===9&&r.low[4]===0&&r.high[3]===0&&r.high[4]===0)||(r.q[3]===18&&r.low[4]===1&&r.high[3]===1);
 const thirteenEight=r=>r.q[2]===18&&r.low[3]===1&&r.high[2]===1&&r.q[3]===9&&r.low[4]===1&&r.high[3]===0&&r.high[4]===0;
 const groups=[
 {target:[1,5,9,12],count:16,predicate:r=>head(r)&&third(r)&&split(r,7,16)},
 {target:[1,5,9,9],count:16,predicate:r=>head(r)&&third(r)&&split(r,4,13)},
 {target:[1,5,9,14],count:10,predicate:r=>head(r)&&third(r)&&fourteen(r)},
 {target:[1,5,9,13],count:16,predicate:r=>head(r)&&third(r)&&split(r,8,17)},
 {target:[1,5,13,8],count:2,predicate:r=>head(r)&&thirteenEight(r)}
 ];
 const retained=[];
 for(const g of groups){
  const q=lookup(g.target,1);
  if(q.states.length!==g.count||!q.states.every(r=>physical(r,q.target,q.clock)&&g.predicate(r)))throw Error("Saved oldest correlation "+g.target);
  if(new Set(q.states.map(r=>JSON.stringify(r))).size!==q.states.length)throw Error("Duplicate saved row");
  retained.push({original_query_index:queries.indexOf(q),target:q.target,clock:1,saved_positions_not_reexecuted:q.examined,states:q.states,all_saved_rows_satisfy_exact_profile:true});
 }
 const excluded=[[1,5,14,11],[1,5,14,14],[1,5,14,12]].map(target=>{
  const q=lookup(target,1);if(q.states.length!==0)throw Error("Previously empty branch is not empty");
  return {original_query_index:queries.indexOf(q),target,saved_positions_not_reexecuted:q.examined,existing_state_count:0};
 });
 const thirds=[];
 for(const target of [[2,11,9,4],[2,11,9,9],[2,11,9,6],[2,11,6,17]]){
  const q=lookup(target,0);
  if(!q.states.every(r=>physical(r,q.target,q.clock)))throw Error("Saved third cells");
  const classified=q.states.map(r=>{
   if(r.q[0]!==1||r.q[1]!==5||r.low[1]!==0||r.low[2]!==0||r.high[1]!==0||r.high[2]!==1)throw Error("Inlet mismatch");
   const next=lookup(r.q,1);
   const eliminated=r.q[2]===14;
   if(eliminated&&next.states.length!==0)throw Error("Excluded third still has saved scalar input");
   if(!eliminated&&!groups.some(g=>JSON.stringify(g.target)===JSON.stringify(r.q)))throw Error("Unexpected surviving third");
   if(!eliminated){
    const expected=r.q[2]===13?[1,0,0,0]:r.q[3]===12?[0,1,1,0]:r.q[3]===9?[0,0,1,1]:r.q[3]===14?[0,1,1,1]:[0,1,1,0];
    if(JSON.stringify([r.low[3],r.low[4],r.high[3],r.high[4]])!==JSON.stringify(expected))throw Error("Third cut correlation");
   }
   return {row:r,classification:eliminated?"EXCLUDED_BY_SAME_GROWING_FOURTH_BOUND":"RETAINED_EXACT_CORRELATED_PROFILE",oldest_saved_count:next.states.length};
  });
  thirds.push({original_query_index:queries.indexOf(q),target:q.target,saved_positions_not_reexecuted:q.examined,classified});
 }
 return {schema:"p196-ten-five-nine-nine-four-incoming-saved-record-correspondence-v1",status:"PASS_SAVED_ROWS_ONLY",original_query_count:queries.length,original_examined_positions_not_reexecuted:queries.reduce((n,q)=>n+q.examined,0),selected_saved_queries:12,selected_existing_states:retained.reduce((n,q)=>n+q.states.length,0)+thirds.reduce((n,q)=>n+q.classified.length,0),retained_oldest_states:60,retained_third_states:5,excluded_third_states:3,retained,thirds,excluded,new_queries:0,new_candidate_enumerations:0,whole_row_existence_claim:false};
}


function fullHeader(s,name){const at=s.indexOf("theorem "+name+"\n");if(at<0)throw Error(name);return s.slice(at,s.indexOf(" := by",at));}
function inputBlock(h){return h.slice(h.indexOf("\n"),h.lastIndexOf(" :\n"));}
function explicitCount(h){let depth=0,start=0,n=0;for(let i=0;i<h.length;i++){if(h[i]==="("){if(!depth)start=i+1;depth++;}if(h[i]===")"){depth--;if(!depth){const b=h.slice(start,i),at=b.indexOf(":");if(at>=0)n+=b.slice(0,at).trim().split(/\s+/).filter(Boolean).length;}}}if(depth)throw Error("Header brackets");return n;}
function verifyReturnAuthor(input){
 const checks=[],check=(name,test,details)=>{if(!test)throw Error(name);checks.push({name,pass:true,...(details===undefined?{}:{details})});};
 const files=Object.fromEntries(input.journal.files.map(x=>[x.key,x.after]));
 const api=JSON.parse(input.api),types=JSON.parse(input.types),g=files.generic,n=files.numeric;
 const count=(s,p)=>s.split(p).length-1;
 check("Six immutable files",input.journal.files.length===6&&input.journal.files.every(x=>gitBlob(x.after)===x.selected_git_blob));
 check("Exact API binding",gitBlob(input.api)===input.api_git_blob&&input.api===files.api);
 check("Exact full-type binding",gitBlob(input.types)===input.types_git_blob&&input.types===files.types);
 check("Seven exact dependency source bodies",input.parent_sources.length===7&&input.parent_sources.every(x=>gitBlob(x.content)===x.git_blob));
 check("Exact original saved data",gitBlob(input.saved_scalar)===input.saved_scalar_git_blob&&input.saved_scalar_git_blob==="48197702a87c114066b4d810c977c51d843dc6d0");
 const inverse=verifyJournal(input.journal);
 check("Six complete forwards and inverses",inverse.length===6&&inverse.every(x=>x.forward_exact&&x.inverse_exact),inverse);
 check("Seven total creation/correction stages",inverse.reduce((a,x)=>a+x.stages,0)===7&&inverse.reduce((a,x)=>a+x.positions,0)===7);
 check("Both source pins",api.ordered_sources[0].source_git_blob===gitBlob(g)&&api.ordered_sources[1].source_git_blob===gitBlob(n));
 check("Both complete audit pins",api.ordered_sources[0].audit===gitBlob(files.generic_audit)&&api.ordered_sources[1].audit===gitBlob(files.numeric_audit));
 check("Full23/10/10 and43 arguments",identical(types.endpoints.map(x=>explicitCount(x.header)),[23,10,10])&&identical(api.explicit_argument_counts,[23,10,10])&&api.total_explicit_arguments===43);
 for(const row of types.endpoints){
  const s=row.module===api.ordered_sources[0].module?g:n,a=row.module===api.ordered_sources[0].module?files.generic_audit:files.numeric_audit;
  const ex=row.header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
  check("Full declaration "+row.name,count(s,row.header+" := by")===1&&count(a,ex+" := by")===1&&a.includes("exact "+row.fully_qualified_name));
 }
 check("Eight nonempty exact definitions",Object.keys(api.full_support_definitions).length===8&&Object.values(api.full_support_definitions).every(s=>typeof s==="string"&&s.length>40&&(g.includes(s)||n.includes(s)))&&identical(api.full_support_definitions,types.full_support_definitions));
 check("Seven nonempty exact imported definitions",api.imported_support_definitions.length===7&&api.imported_support_definitions.every(d=>d.definition.length>40&&input.parent_sources.some(s=>s.git_blob===d.source_git_blob&&s.content.includes(d.definition))));
 const pg=input.parent_sources.find(x=>x.git_blob==="53629bf6c72724c50148567a94ea3bcc69752fb7").content;
 const pn=input.parent_sources.find(x=>x.git_blob==="93571cdfdd2c058bfae6f67f18a2ed3760f8d21f").content;
 for(const [now,old,s,p] of [["four_incoming_ten_five_nine_nine_return","four_incoming_ten_five_nine_nine_refinement",g,pg],["four_reverse_add_ten_five_nine_nine_return","four_reverse_add_ten_five_nine_nine_refinement",n,pn],["actual196_ten_five_nine_nine_return","actual196_ten_five_nine_nine_refinement",n,pn]])
  check("Unchanged full caller inputs "+now,inputBlock(fullHeader(s,now))===inputBlock(fullHeader(p,old)));

 check("Single generic parent call",count(g,"have hold := four_incoming_ten_five_nine_nine_refinement\n")===1);
 check("Single clock inlet call",count(g,"have hclock := two_incoming_two_eleven_clock v c V C hv hc hVC hvc")===1);
 check("Width equations derived from SAME joins",g.includes("have hCBeq : C = B := by simpa only [nextWidth, hcNG, if_true] using hCB")&&g.includes("(by rw [hCB]; exact hB)"));
 check("Nearest growing arm unchanged",api.full_support_definitions.FourIncomingReturn.includes("(carry a A = 1 ∧ GrowingProfile a A) ∨")&&g.includes("· exact Or.inl hG"));
 check("Prior a/b profiles retained",g.includes("have hbSaved := hbProfile")&&g.includes("⟨haNG, hbNG, hBAeq, haProfile, hbSaved, hCBeq, hclockSaved, htailNew⟩"));
 check("13 ordinary scalar helpers",[...g.matchAll(/^private theorem /gm)].length===13&&[...g.matchAll(/^theorem /gm)].length===1);
 check("Explicit low bounds and reflected equations",g.includes("q i ≤ 18 ∧ carry q i ≤ 1 ∧ carry q (i+1) ≤ 1 ∧")&&g.includes("carry_bounded q L hq.2.2.1 (i+1) (by omega)")&&g.includes("(folded_carry_transition q L i hi hq.2.2.2.1).2.symm"));
 check("Delay indices normalized before rewriting",g.includes("rw [hi1] at hd1\n  rw [hi2] at hd2\n  rw [hd1] at he2\n  rw [hd2] at he3"));
 check("Known low cuts normalize later recurrences",count(g,"rw [hl2] at hl3eq")>=4&&count(g,"rw [hl3] at hl4eq")>=5);
 check("c2=14 exclusion keeps SAME fourth join",g.includes("have hbound := growing_fourteen_third_bounds_fourth v V hv hV hvG hhead hv2")&&g.includes("rw [hvc 3 (by omega)] at hbound"));
 check("All four old correlated branches supplied",g.includes("rcases htail with hcase | hcase | hcase | hcase")&&count(g,"rcases hcase with ⟨ha2, ha3, hb2, hb3, hbl3, hbl4, hbr3, hbr4⟩")===4);
 const oldDef=api.imported_support_definitions.find(d=>d.name==="CanonicalFourIncoming").definition;
 const expected=oldDef.replace("def CanonicalFourIncoming","def CanonicalFourIncomingReturn").replace("    FourIncomingRefinement (columnSum b B) (columnSum a A) B A","    FourIncomingRefinement (columnSum b B) (columnSum a A) B A ∧\n    FourIncomingReturn (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A) V C B A");
 check("All eight canonical witnesses and seventeen parent fields literal",api.full_support_definitions.CanonicalFourIncomingReturn===expected);
 check("Numeric public parent reused once",count(n,"have hparent := four_reverse_add_ten_five_nine_nine_refinement\n")===1);
 check("Actual public parent reused once",count(n,"have hparent := actual196_ten_five_nine_nine_refinement\n")===1);
 check("No new canonical representative construction",!n.includes("canonical_exists")&&!n.includes("representation_next")&&!n.includes("canonical_step_pair_predecessor"));
 check("All supplied canonical joins forwarded",n.includes("V C B A hvAdm hcAdm hbAdm haAdm hVC hvc hCB hcb hBA hba")&&n.includes("(by rw [hAL]; exact hL)")&&n.includes("hVC, hvc, hold, hnew⟩"));
 check("Full same-target transport for all four columns",[0,1,2,3].every(i=>n.includes("((hda "+i+" (by omega)).symm.trans h"+i+")")));
 check("No proof hole or unsafe/private adapter",![g,n].some(s=>/\bsorry\b|\badmit\b|^axiom |^elab |^unsafe |mkPrivateName|by_contra/m.test(s)));
 check("Same ordinary source resource options",[g,n].every(s=>s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 2000000")&&s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")));
 check("Exact1/2 source axioms and imported example counts",[...g.matchAll(/^#print axioms /gm)].length===1&&[...n.matchAll(/^#print axioms /gm)].length===2&&[...files.generic_audit.matchAll(/^example\b/gm)].length===1&&[...files.numeric_audit.matchAll(/^example\b/gm)].length===2);

 const graph=new Map(api.external_project_closure.map(x=>[x.module,x.project_imports]));
 for(const row of api.ordered_sources)graph.set(row.module,row.direct_imports);
 check("Complete ten-module project source closure",graph.size===10&&[...graph.values()].flat().every(x=>graph.has(x))&&api.external_project_closure.length===8);
 check("Actual imports agree with all supplied source bodies",input.parent_sources.every(x=>identical([...x.content.matchAll(/^import (P196\..+)$/gm)].map(m=>m[1]),graph.get(x.module)))&&api.ordered_sources.every((x,i)=>identical([...([g,n][i]).matchAll(/^import (P196\..+)$/gm)].map(m=>m[1]),x.direct_imports)));
 check("Three accepted source inputs and five pending external inputs",api.external_project_closure.filter(x=>x.status==="ACCEPTED_EXISTING").length===3&&api.external_project_closure.filter(x=>x.status.includes("NATIVE_PENDING")).length===5);
 check("No failed211 nine-source dependency introduced",![...graph.keys()].some(x=>/ZeroGapTenFiveZeroNineIncomingReturn|ZeroGapTenFourteenNineNineIncomingReturn|ZeroGapTenFourteenZeroIncomingReturn/.test(x)));
 const saved=verifySavedReturnRecords(input.saved_scalar);
 check("Reproduce only68 already-saved rows",identical(saved,input.expected_saved_correspondence)&&saved.selected_existing_states===68&&saved.retained_oldest_states===60&&saved.retained_third_states===5&&saved.excluded_third_states===3);
 check("No new scalar query or census",saved.new_queries===0&&saved.new_candidate_enumerations===0&&api.mathematical_scope.new_scalar_queries===0&&api.mathematical_scope.new_graph_or_census===0);
 check("Special c3=14/v3=9 reflected-zero correlation is explicit",api.full_support_definitions.OldestFourteenFourth.includes("v 2 = 5 ∧ carry v 3 = 0 ∧ carry v (V-2) = 0 ∧\n   v 3 = 9 ∧ carry v 4 = 0 ∧ carry v (V-3) = 0 ∧ carry v (V-4) = 0"));
 check("Special13/8 input retains both final reflected zeros",api.full_support_definitions.OldestThirteenEight.includes("v 2 = 18 ∧ carry v 3 = 1 ∧ carry v (V-2) = 1 ∧\n  v 3 = 9 ∧ carry v 4 = 1 ∧ carry v (V-3) = 0 ∧ carry v (V-4) = 0"));
 check("Explicit necessary-only source scope",api.native.executed===false&&api.native.accepted===false&&api.current_six_gate_changed===false&&api.mathematical_scope.no_occurrence_claim===true&&api.mathematical_scope.no_global_196_verdict===true&&api.mathematical_scope.additional_caller_premises.length===0);
 check("No source-author execution",Object.values(input.journal.execution).every(x=>x===false));
 return {schema:"p196-ten-five-nine-nine-four-incoming-return-author-mechanical-v1",status:"PASS_SOURCE_ONLY",checks_passed:checks.length,checks,inverse,saved_record_summary:{queries:saved.selected_saved_queries,existing_states:saved.selected_existing_states,retained_oldest_states:60,retained_third_states:5,excluded_third_states:3,new_queries:0,new_enumerations:0},public_argument_counts:[23,10,10],full_support_definitions:8,external_source_closure:8,total_project_closure:10,source_native_status:"PENDING",execution:{pure_javascript:true,lean:false,controller:false,provider:false,ref_change:false}};
}
