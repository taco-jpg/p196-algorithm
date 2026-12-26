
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


function imports(s){return [...s.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
function splitHeader(header){
 const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);if(!lead)throw Error("not theorem");
 const names=[];let i=lead[0].length;
 while(i<header.length){
  while(/\s/.test(header[i]||""))i++;
  if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim(),binder_prefix:header.slice(0,i)};
  if(header[i]!=="(")throw Error("unexpected binder at "+i+" "+header.slice(i,i+40));
  let start=++i,depth=1;
  for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
  if(depth)throw Error("unbalanced binder");
  const body=header.slice(start,i-1),colon=body.indexOf(":");if(colon<1)throw Error("binder type");
  names.push(...body.slice(0,colon).trim().split(/\s+/));
 }
 throw Error("no result");
}
function epModule(e,a){return e.module||((e.name||"").includes(".")?e.name.slice(0,e.name.lastIndexOf(".")):a.module);}
function endpointsFor(a,module){
 return (a.endpoints||a.public_endpoints||[]).filter(e=>epModule(e,a)===module).map(e=>{
  const header=e.full_public_type||e.header;
  const p=splitHeader(header),count=e.explicit_argument_count??e.arity??(typeof e.explicit_arguments==="number"?e.explicit_arguments:undefined);
  const suppliedArgs=e.argument_order||e.args||(Array.isArray(e.explicit_arguments)?e.explicit_arguments:undefined);
  if(count!==undefined&&count!==p.args.length)throw Error("API count "+p.name);
  if(suppliedArgs&&JSON.stringify(suppliedArgs)!==JSON.stringify(p.args))throw Error("API args "+p.name);
  return {name:p.name,qualified:module+"."+p.name,header,args:p.args,arity:p.args.length,result:p.result};
 });
}
function statement(s,name){
 const mark="theorem "+name;const start=s.indexOf(mark),end=s.indexOf(" := by",start);if(start<0||end<0)throw Error(name);
 return s.slice(start,end);
}
function containsLiteral(v,s){if(typeof v==="string")return v===s; if(Array.isArray(v))return v.some(x=>containsLiteral(x,s));if(v&&typeof v==="object")return Object.values(v).some(x=>containsLiteral(x,s));return false;}
function topDecl(s,n){
 const m=new RegExp("^(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive) "+n+"\\b","m").exec(s);
 if(!m)throw Error("missing declaration "+n);
 const r=s.slice(m.index),e=/\n(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive|#print|#check|end)\b/.exec(r);
 return r.slice(0,e?e.index:r.length).replace(/\n\/--[\s\S]*$/,"").trimEnd();
}


function verifySharpWidths(input) {
  const checks=[];
  function check(name,ok,detail) {
    checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
    if(!ok) throw Error("CHECK FAILED: "+name);
  }
  function count(s,t) { return s.split(t).length-1; }
  function equal(a,b) { return JSON.stringify(a)===JSON.stringify(b); }
  function completeHeader(s,name) {
    const start=s.indexOf("theorem "+name+"\n");
    const end=s.indexOf(" := by",start);
    if(start<0||end<0)throw Error("Missing full declaration boundary "+name);
    return s.slice(start,end);
  }
  const records=Object.entries(input).filter(([k,v])=>v&&typeof v==="object"&&typeof v.git_blob==="string"&&typeof v.text==="string");
  for(const [key,row] of records) check("Exact literal Git identity: "+key,gitBlob(row.text)===row.git_blob);
  const s=input.source.text, parent=input.parent.text;
  const api=JSON.parse(input.api.text), types=JSON.parse(input.types.text), inv=JSON.parse(input.inverse.text);
  const pApi=JSON.parse(input.parent_api.text), pTypes=JSON.parse(input.parent_types.text);
  const oldName="four_incoming_ten_four_eighteen_nine_sixth_column_return";
  const name="four_incoming_ten_four_eighteen_nine_sharp_widths";
  const module="P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSharpWidths";
  const oldHeader=completeHeader(parent,oldName), header=completeHeader(s,name);
  const old=splitHeader(oldHeader), current=splitHeader(header);
  const expectedArgs=["v","c","b","a","V","C","B","A","hv","hc","hb","ha","hVC","hCB","hBA","hvc","hcb","hba","hW","h0","h1","h2","h3"];
  const append="14 ≤ C ∧ 13 ≤ V ∧ C = V + 1 ∧ B = C ∧ A = C ∧\n    nextWidth a A = C ∧ 14 ≤ nextWidth a A";
  check("Full23 exact argument order",equal(current.args,expectedArgs)&&equal(old.args,expectedArgs));
  check("No caller premise altered",old.binder_prefix.replace("theorem "+oldName,"theorem "+name)===current.binder_prefix);
  check("Entire rawSixth result is retained as first conjunct",current.result==="("+old.result+") ∧\n    "+append);
  check("Selected complete source header matches API",api.endpoints.length===1&&api.endpoints[0].full_public_type===header&&api.endpoints[0].explicit_argument_count===23&&equal(api.endpoints[0].argument_order,expectedArgs));
  check("Full type and result match source",types.endpoints[0].full_public_type===header&&types.endpoints[0].result===current.result&&types.retained_parent.full_public_type===oldHeader&&types.retained_parent.full_result===old.result);
  check("Parent API and parent full-types retain the same header",containsLiteral(pApi,oldHeader)&&containsLiteral(pTypes,oldHeader));
  check("Exactly one unchanged parent application",count(s,"have hOld := "+oldName+"\n    "+expectedArgs.join(" "))===1&&count(s,oldName)===1);
  check("Complete old proof result retained before decomposition",s.includes("have hRetained := hOld\n  obtain ⟨hFifth, hSixth⟩ := hOld"));
  check("Returned tuple has exact eight ordered fields",s.includes("exact ⟨hRetained, hC14, hV13, hVplus.symm, hBC, hAC, hTarget, by omega⟩"));
  check("Only the frozen Foundation and rawSixth are imported",equal(imports(s),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn"]));
  check("One new public theorem and no new definition", [...s.matchAll(/^theorem /gm)].length===1&&!/^(?:private )?(?:def|axiom|opaque|abbrev|instance|elab|macro) /m.test(s));
  check("No proof holes or native evaluator",!/\b(?:sorry|admit|native_decide|run_tac|unsafe)\b/.test(s)&&!/^#eval\b/m.test(s));
  const oldOptions=[...parent.matchAll(/^set_option .+$/gm)].map(x=>x[0]);
  const options=[...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]);
  check("Original proof options retained without cap increase",equal(oldOptions,options));
  check("Explicit source-pending status and no actual occurrence assertion",s.includes("SOURCE_ONLY_NATIVE_PENDING.")&&s.includes("does not assert actual196 occurrence."));
  check("One axiom print targets the full new theorem",equal([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[name]));
  const auditHeader=header.replace("theorem "+name,"example");
  check("Full imported example binds the complete result boundary",count(input.audit.text,auditHeader+" := by")===1);
  check("Full imported call preserves all23 arguments",count(input.audit.text,"exact "+name+" "+expectedArgs.join(" "))===1);
  check("Imported audit targets the new module",imports(input.audit.text).length===1&&imports(input.audit.text)[0]===module&&input.audit.text.includes("#check @"+module+"."+name));
  check("API source, audit and types pins match full bytes",api.sources[0].source_git_blob===input.source.git_blob&&api.full_imported_audit.git_blob===input.audit.git_blob&&api.full_types_git_blob===input.types.git_blob);
  check("API has no new caller premise or support definition",types.new_caller_premises.length===0&&api.new_support_definitions.length===0);
  check("Current exact Clock is5207, not a historical snapshot",api.relevant_transitive_source_pins["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"]===input.clock.git_blob&&input.clock.git_blob==="5207a3b59edc247497c92b80195729de356335ed");
  const support=api.imported_support_definitions;
  for(const k of ["OldestSixthNine","SixthColumnSplit"])
    check("Complete source-bound support definition: "+k,support[k]===pApi.full_support_definitions[k]&&parent.includes(support[k]));
  check("Complete Fifth support definition preserved",support.OldestFourteenFifth===pApi.retained_prior_support_definitions.OldestFourteenFifth&&input.fifth.text.includes(support.OldestFourteenFifth));
  check("Complete raw-return definitions preserved",support.raw_return_block===pApi.retained_raw_support_definitions&&input.raw_return.text.includes(support.raw_return_block));
  check("Complete current clock definition preserved",support.TwoElevenIncomingClockProfile===pApi.retained_clock_definition&&input.clock.text.includes(support.TwoElevenIncomingClockProfile));
  check("Raw SAME width relations are exact",input.raw_return.text.includes("B = A ∧ C = B ∧ TwoElevenIncomingClockProfile v c V C"));
  check("Clock supplies actual oldest growth and V+1=C",support.TwoElevenIncomingClockProfile.includes("4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧\n  carry v V = 1 ∧ carry q Q = 0"));
  check("Admissibility provides symmetry and true centre parity",input.foundation.text.includes("(∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
  check("Carry recurrence is the exact Foundation definition",input.foundation.text.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
  check("Growing-centre public lemma has the required full type",input.foundation.text.includes("theorem even_center_overflow (q : Nat → Nat) (k : Nat)\n    (hc : carry q (2 * k) = 1) :\n    nextColumns q (2 * k) k = 2 * extended q (2 * k) k := by"));
  check("Nongrowing-centre public lemma has the required full type",input.foundation.text.includes("theorem odd_center_no_overflow (q : Nat → Nat) (k : Nat)\n    (hc : carry q (2 * k + 1) = 0) :\n    nextColumns q (2 * k + 1) k = 2 * ((q k + carry q k) % 10) := by"));
  check("Width proof splits exactly the three missing widths",equal([...s.matchAll(/by_cases hC(11|12|13) : C = (11|12|13)/g)].map(m=>[Number(m[1]),Number(m[2])]),[[11,11],[12,12],[13,13]]));
  check("Both parity contradictions use actual Admissible centre facts",s.includes("hc.2.2.2.2 5 (by omega) (by omega)")&&s.includes("hv.2.2.2.2 5 (by omega) (by omega)"));
  check("Width11 mirror is the SAME oldest row4↔5",s.includes("have hMirror := hv.2.2.2.1 4 (by omega)")&&s.includes("simpa only [hV10, Nat.reduceSub] using hMirror"));
  check("Width12 and13 carry coincidences use exact indices",s.includes("simpa only [hC12, Nat.reduceSub] using hch6")&&s.includes("simpa only [hV12, Nat.reduceSub] using hvh6"));
  check("Width13 oldest centre uses actual even growth lemma",s.includes("have hVcentre := even_center_overflow v 6 hvGrow12")&&s.includes("have h65 : v 6 = v 5"));
  check("Width13 middle centre uses actual nongrowth lemma",s.includes("have hCcentre := odd_center_no_overflow c 6 hcNongrow13"));
  check("Width13 uses the SAME two full joins at index6",s.includes("simpa only [hV12] using hvc 6 (by omega)")&&s.includes("simpa only [hC13] using hcb 6 (by omega)"));
  check("Both correlated oldest cases remain separate",s.includes("rcases hOldest with ⟨hv5, hvl6, hvh5⟩ |\n                ⟨hv4, hv5, hvl6, hvh5, hvh6⟩"));
  check("Width13 contradiction uses b's exact low6/high7 recurrence",s.includes("simpa only [hB13, Nat.reduceSub] using hbh6")&&s.includes("have hbStep : carry b 7 = (b 6 + carry b 6) / 10 := rfl")&&s.includes("rw [hb6, hbl6] at hbStep"));
  check("No extra a6 premise, join or coefficient is introduced",!s.includes("hba 6")&&!/\ba 6\b/.test(s));
  check("Target equality uses the original a nongrowth clock",s.includes("simpa only [nextWidth, haNG, if_true] using hAC"));
  const leaves=[
    {case:"C11/c5=8",C:11,V:10,reflection:10-1-4,required:[18,9],contradiction:10-1-4===5&&18!==9},
    {case:"C11/c5=9",C:11,centre:11-1-5,coefficient:9,remainder:9%2,contradiction:11-1-5===5&&9%2!==0},
    {case:"C12/c5=8",C:12,V:11,centre:11-1-5,coefficient:9,remainder:9%2,contradiction:11-1-5===5&&9%2!==0},
    {case:"C12/c5=9",C:12,cut:12-6,low:1,high:0,contradiction:12-6===6&&1!==0},
    {case:"C13/c5=8",C:13,V:12,cut:12-6,low:1,high:0,contradiction:12-6===6&&1!==0}
  ];
  for(const tuple of [[0,0],[9,1]]) {
    const [v5,vLow6]=tuple,c6=2*((v5+vLow6)%10),cLow6=1,b6=2*((c6+cLow6)%10),bLow6=0,bNext=Math.floor((b6+bLow6)/10);
    leaves.push({case:"C13/c5=9/v5="+v5,C:13,V:12,reflection:12-1-6,v5,vLow6,c6,cLow6,b6,bLow6,bNext,requiredBNext:1,contradiction:12-1-6===5&&c6===0&&b6===2&&bNext===0&&bNext!==1});
  }
  for(const row of leaves)check("Prescribed centre contradiction: "+row.case,row.contradiction,row);
  check("Seven prescribed cases only; no census",leaves.length===7&&input.actions.census===0);
  check("Existing finite sharpness source has exact13-to14 widths",input.existing_control.text.includes("def controlWidth (r : Nat) : Nat := if r = 0 then 13 else 14")&&api.finite_sharpness_reference.source===input.existing_control.git_blob);
  check("Finite control remains a reference, not a new import",!imports(s).some(m=>m.endsWith("FiniteControls"))&&input.existing_control.text.includes("It has seed residues4 modulo11 and0 modulo3"));
  check("Exactly four complete creation pairs",inv.creations.length===4);
  const selectedTexts=[s,input.api.text,input.types.text,input.audit.text];
  for(let i=0;i<inv.creations.length;i++){
    const c=inv.creations[i];
    check("Complete creation and inverse "+i,c.before===""&&c.after===selectedTexts[i]&&gitBlob(c.before)===c.before_git_blob&&gitBlob(c.after)===c.after_git_blob&&utf8(c.after).length===c.bytes);
  }
  let stageText="";
  for(const [i,st] of inv.source_append_derivation.stages.entries()){
    const next=stageText+st.inserted;
    check("Full source append stage "+i,st.position===stageText.length&&st.before===stageText&&st.after===next&&gitBlob(stageText)===st.before_git_blob&&gitBlob(next)===st.after_git_blob);
    stageText=next;
  }
  check("Full source append derivative is selected source",stageText===s&&inv.source_append_derivation.stage_count===4);
  for(const st of [...inv.source_append_derivation.stages].reverse()){
    if(stageText!==st.after||!stageText.endsWith(st.inserted))throw Error("source inverse");
    stageText=stageText.slice(0,st.position);
    if(stageText!==st.before)throw Error("source inverse prefix");
  }
  check("Complete source append inverse returns empty creation",stageText==="");
  let h=inv.full_header_derivation.before;
  check("Header derivative begins at the literal parent",h===oldHeader);
  for(const [i,st] of inv.full_header_derivation.stages.entries()){
    const pos=[];for(let at=h.indexOf(st.before);at>=0;at=h.indexOf(st.before,at+st.before.length))pos.push(at);
    const at=pos[0],next=h.slice(0,at)+st.after+h.slice(at+st.before.length);
    check("Header exact positional stage "+i,pos.length===1&&equal(pos,st.positions)&&st.occurrences===1&&gitBlob(h)===st.before_git_blob&&gitBlob(next)===st.after_git_blob);
    h=next;
  }
  check("Header forward derivative is exact full23 header",h===header&&h===inv.full_header_derivation.after);
  for(const st of [...inv.full_header_derivation.stages].reverse()){
    const at=st.positions[0];if(h.slice(at,at+st.after.length)!==st.after)throw Error("header inverse position");
    h=h.slice(0,at)+st.before+h.slice(at+st.after.length);
    if(gitBlob(h)!==st.before_git_blob)throw Error("header inverse hash");
  }
  check("Header full inverse restores original caller/result",h===oldHeader);
  check("No historical source was changed",inv.changes_to_existing_sources.length===0);
  check("No runtime/provider/ref/census actions",Object.values(input.actions).every(v=>v===0)&&equal(api.actions,input.actions));
  return {schema:"p196-ten-four-eighteen-nine-sharp-widths-author-checks-v1",status:"SOURCE_ONLY_CHECKS_PASS_NATIVE_PENDING",check_count:checks.length,checks,selected_source:input.source.git_blob,api:input.api.git_blob,types:input.types.git_blob,audit:input.audit.git_blob,inverse:input.inverse.git_blob,full_argument_count:23,retained_parent_result:true,appended_widths:{C:14,V:13},prescribed_cases:leaves,new_census_queries:0,actions:input.actions,limitations:["Source, full-header, inverse and seven fixed branch-arithmetic checks only.","No Lean or compiler invocation. Kernel acceptance is pending.","No actual196 age or occurrence theorem is asserted by this generic source.","The separate finite13-to14 control is cited without a new control calculation."]};
}
