(function(input){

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

function verifyTenThirteen(x){
 const checks=[];function ck(name,ok,evidence={}){checks.push({id:checks.length+1,name,pass:!!ok,evidence});if(!ok)throw Error(name);}
 const s=x.source,a=x.api,flat=t=>t.replace(/\s+/g,"");
 function decl(text,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(text);if(!m)throw Error(name);const rest=text.slice(m.index),next=/\n(?:private theorem|theorem|def|#print|end)\b/.exec(rest);let out=rest.slice(0,next?next.index:rest.length).trimEnd();const doc=/\n\/--[\s\S]*?-\/\s*$/.exec(out);if(doc)out=out.slice(0,doc.index).trimEnd();return out;}
 function params(t){let depth=0,start=0,out=[];for(let i=t.indexOf("\n");i<t.length;i++){if(t[i]===":"&&!depth)break;if(t[i]==="("){if(!depth)start=i;depth++;}else if(t[i]===")"){depth--;if(!depth)out.push(...t.slice(start+1,i).split(":")[0].trim().split(/\s+/));}}return out;}
 ck("Complete selected8737-byte source identity",gitBlob(s)==="50864499c100ec0ca70d3ef40dcf54af139a8561"&&utf8(s).length===8737&&a.source_git_blob===gitBlob(s));
 ck("Accepted Foundation identity",gitBlob(x.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("Exact82 source donor identity",gitBlob(x.donor)==="f696889c0ae88ae8a4151f8c43fd56eb51baee97");
 ck("Sole Foundation import",identical([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"])&&identical(a.imports,["P196.Foundations.LychrelDigitSums"]));
 ck("Three unspecialized public5/5/8 headers",a.endpoints.length===3&&identical(a.endpoints.map(e=>e.explicit_argument_count),[5,5,8])&&(s.match(/^theorem /gm)||[]).length===3&&a.endpoints.every(e=>e.full_public_type.trim().length>0&&s.split(e.full_public_type+" := by").length===2&&identical(params(e.full_public_type),e.argument_order)));
 ck("Exact argument orders",identical(a.endpoints.map(e=>e.argument_order),[["q","L","hq","hG","h0"],["q","L","hq","h0","h1"],["q","L","hq","hW","h0","h1","h2","h3"]]));
 ck("Growing bound has no caller width or extra prefix assumption",!a.endpoints[0].full_public_type.includes("nextWidth")&&!a.endpoints[0].full_public_type.includes("≤ L")&&a.endpoints[0].full_public_type.endsWith("nextColumns q L 1 ≤ 9"));
 ck("NG corollary has only outer10 and actual second≥10",a.endpoints[1].full_public_type.includes("(h1 : 10 ≤ nextColumns q L 1)")&&!a.endpoints[1].full_public_type.includes("nextWidth")&&a.endpoints[1].full_public_type.endsWith("carry q L = 0"));
 ck("Four-column caller retains target width only",a.endpoints[2].full_public_type.includes("(hW : 4 ≤ nextWidth q L)")&&!a.endpoints[2].full_public_type.includes("(hL :")&&[0,1].every(i=>a.endpoints[2].full_public_type.includes("(h"+i+" : nextColumns q L "+i+" = "+[10,13][i]+")")));
 ck("All four output alternatives remain explicit",["(h2 : nextColumns q L 2 = 5 ∨ nextColumns q L 2 = 14)","(h3 : nextColumns q L 3 = 5 ∨ nextColumns q L 3 = 14)"].every(t=>a.endpoints[2].full_public_type.includes(t)));
 const helpers=a.existing_argument_reuse.reused_private_declarations;
 ck("Both complete private identity suppliers are exact82 copies",helpers.length===2&&helpers.every(v=>v.full_declaration===decl(s,v.name)&&v.full_declaration===decl(x.donor,v.name)&&v.git_blob===gitBlob(v.full_declaration))&&(s.match(/^private theorem /gm)||[]).length===2);
 ck("Existing argument ownership is explicitly attributed",a.existing_argument_reuse.owner==="manager82"&&a.existing_argument_reuse.source_git_blob===gitBlob(x.donor)&&s.includes("f696889c0ae88ae8a4151f8c43fd56eb51baee97")&&s.includes("already uses only the first two outputs"));
 ck("Accepted private f04e supplier is not imported by inaccessible name",!s.includes("ZeroGapOuterTenIncomingPrefixes")&&!s.includes("accepted")&&a.existing_argument_reuse.accepted_related_private_source==="f04e9e2f4765d95b7999527cb6730768a964c6d7");
 ck("All eight exact Foundation identities/definitions retained",Object.keys(a.accepted_api_signatures).length===8&&Object.values(a.accepted_api_signatures).every(t=>t.trim().length>0&&x.foundation.includes(t)));
 const bound=decl(s,a.endpoints[0].short_name),ng=decl(s,a.endpoints[1].short_name),profileProof=decl(s,a.endpoints[2].short_name);
 ck("Outer head derives q0/low1/high1",bound.includes("overflow_head q L 10 hq hG h0")&&bound.includes("q 0 = 9 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1"));
 ck("Width1 is handled before interior column1",bound.includes("have hLpos : 0 < L := hq.1")&&bound.includes("by_cases hEq : L = 1")&&bound.includes("have hc1 : carry q 1 = 1 := by simpa only [hEq] using hG")&&bound.indexOf("have hL2 : 2 ≤ L")<bound.indexOf("next_column_overflow_interior q L 1"));
 ck("Only active column1 used for the growing bound",bound.includes("next_column_overflow_interior q L 1\n    (by decide) (by omega)")&&!bound.includes("q L 2\n")&&!bound.includes("q L 3"));
 ck("Exact boundary indices normalized before growing arithmetic",bound.includes("have hIndex : L-1+1 = L := by omega")&&bound.includes("Nat.reduceAdd, Nat.reduceSub, hIndex, hG, hq0, hl1, hh1"));
 ck("The bound uses the actual low2 recurrence and remainder identity",bound.includes("have hLow : carry q 2 = (q 1 + carry q 1) / 10 := rfl")&&bound.includes("rw [hl1, Nat.add_zero] at hLow")&&bound.includes("Nat.mod_add_div (q 1) 10")&&bound.includes("Nat.mod_lt (q 1)"));
 ck("NG corollary splits only the actual bounded terminal carry",ng.includes("carry_bounded q L hq.2.2.1 L (Nat.le_refl L)")&&ng.includes("by_cases hNG : carry q L = 0")&&ng.includes("growing_outer_ten_second_le_nine q L hq hG h0"));
 const def=a.full_support_definitions.TenThirteenFiveFourteenIncomingProfile;
 ck("Complete profile definition nonempty and exact",typeof def==="string"&&def.trim().length>0&&def===decl(s,"TenThirteenFiveFourteenIncomingProfile")&&Object.keys(a.full_support_definitions).length===1);
 const rows=a.profile_binding.branch_rows;
 const expected=[
 {target:[10,13,5,5],source:[5,6,12,12],low:[0,0,0,1,1],reflected:[0,0,1,1,0]},
 {target:[10,13,5,14],source:[5,6,12,16],low:[0,0,0,1,1],reflected:[0,0,1,1,1]},
 {target:[10,13,14,5],source:[5,6,17,2],low:[0,0,0,1,0],reflected:[0,0,1,0,0]},
 {target:[10,13,14,14],source:[5,6,17,6],low:[0,0,0,1,0],reflected:[0,0,1,0,1]}
 ];
 ck("Four exact correlated NG rows, no Cartesian expansion",rows.length===4&&rows.every((r,i)=>identical({target:r.target,source:r.source,low:r.low,reflected:r.reflected},expected[i])));
 const common=["4 ≤ L","carry q L = 0","q 0 = 5","q 1 = 6","carry q 1 = 0","carry q 2 = 0","carry q 3 = 1","carry q (L-1) = 0","carry q (L-2) = 1"];
 ck("All nine common field types and constructor bindings",identical(a.profile_binding.common_fields.map(v=>v.type),common)&&profileProof.includes("refine ⟨hL, hNG, hq0, hq1, hl1, hl2, hl3, hh1, hh2, ?_⟩"));
 const branch=r=>`(nextColumns q L 2 = ${r.target[2]} ∧ nextColumns q L 3 = ${r.target[3]} ∧ q 2 = ${r.source[2]} ∧ q 3 = ${r.source[3]} ∧ carry q 4 = ${r.low[4]} ∧ carry q (L-3) = ${r.reflected[3]} ∧ carry q (L-4) = ${r.reflected[4]})`;
 ck("Full result contains exactly four seven-field correlated alternatives",flat(def.split(":=")[1])===flat(common.join(" ∧ ")+" ∧ ("+rows.map(branch).join(" ∨ ")+")"));
 ck("The displayed branches retain every low/reflected cut",rows.every(r=>r.low.length===5&&r.reflected.length===5&&r.low[0]===0&&r.reflected[0]===0)&&identical(a.profile_binding.branch_field_order,["nextColumns q L 2","nextColumns q L 3","q 2","q 3","carry q 4","carry q (L-3)","carry q (L-4)"]));
 const displayed=[];
 for(const r of rows)for(let i=0;i<4;i++){const lowNext=Math.floor((r.source[i]+r.low[i])/10),highPrev=Math.floor((r.source[i]+r.reflected[i+1])/10),out=(r.source[i]+r.low[i])%10+(r.source[i]+r.reflected[i+1])%10;displayed.push({target:r.target,column:i,low_next:lowNext,reflected_previous:highPrev,emission:out,pass:lowNext===r.low[i+1]&&highPrev===r.reflected[i]&&out===r.target[i]});}
 ck("Sixteen displayed-cell consistency checks, no state search",displayed.length===16&&displayed.every(v=>v.pass),{checked_cells:16,unknown_state_enumerations:0});
 ck("Profile derives NG and then sourcewidth4 from SAME targetwidth",profileProof.includes("outer_ten_large_second_forces_nongrowth q L hq h0 (by omega)")&&profileProof.includes("simpa only [nextWidth, hNG, if_true] using hW"));
 ck("Four actual NG cells only, all original q/L retained",["folded_step q L 0 0 0 10","folded_step q L 1 0 0 13","folded_step q L 2 0 1 (nextColumns q L 2)","folded_step q L 3 1 (carry q (L-3)) (nextColumns q L 3)"].every(t=>profileProof.includes(t))&&(profileProof.match(/folded_step q L/g)||[]).length===4);
 ck("All four reflected bounds normalize literal indices",["change carry q (L-1) ≤ 1 at h1b","change carry q (L-2) ≤ 1 at h2b","change carry q (L-3) ≤ 1 at h3b","change carry q (L-4) ≤ 1 at h4b"].every(t=>profileProof.includes(t)));
 ck("All four actual low bounds and recurrences are explicit",[1,2,3,4].every(i=>profileProof.includes("change carry q "+i+" ≤ 1 at l"+i))&&["change carry q 1 = q 0 / 10","change carry q 2 = q 1 / 10","change carry q 3 = q 2 / 10","change carry q 4 = (q 3 + 1) / 10"].every(t=>profileProof.includes(t)));
 ck("Third alternatives retain the reflected correlation",profileProof.includes("(nextColumns q L 2 = 5 ∧ q 2 = 12 ∧\n        carry q 3 = 1 ∧ carry q (L-3) = 1)")&&profileProof.includes("(nextColumns q L 2 = 14 ∧ q 2 = 17 ∧\n        carry q 3 = 1 ∧ carry q (L-3) = 0)"));
 ck("All four final branch constructors are present",["⟨hFive, hFive3, hq2, by omega, by omega, hh3, by omega⟩","⟨hFive, hFourteen3, hq2, by omega, by omega, hh3, by omega⟩","⟨hFourteen, hFive3, hq2, by omega, by omega, hh3, by omega⟩","⟨hFourteen, hFourteen3, hq2, by omega, by omega, hh3, by omega⟩"].every(t=>profileProof.includes(t)));
 ck("Full imported5/5/8 examples and exact argument calls",a.endpoints.every(e=>x.audit.split(e.full_public_type.replace(/^theorem \w+/,"example")+" := by").length===2&&x.audit.includes("exact "+e.short_name+" "+e.argument_order.join(" ")))&&(x.audit.match(/^example$/gm)||[]).length===3);
 ck("All three unspecialized checks and full audits",a.endpoints.every(e=>x.audit.includes("#check @"+e.name)&&x.audit.includes("#print axioms "+e.name)));
 ck("Source audit inventory exactly three",identical([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),a.endpoints.map(e=>e.short_name)));
 ck("Full18-argument type artifact and definition exact",identical(x.types.explicit_argument_counts,[5,5,8])&&x.types.total_explicit_arguments===18&&a.endpoints.every(e=>x.types.types[e.name]===e.full_public_type)&&identical(x.types.full_support_definitions,a.full_support_definitions)&&identical(x.types.complete_branch_rows,rows));
 ck("No proof bypass, imported private resolver or unsupported by_contra",!/\b(?:sorry|admit|axiom|unsafe|native_decide|mkConst|mkPrivateNameCore|elab|by_contra)\b/.test(s.replace(/#print axioms/g,"")));
 ck("Resource options unchanged from acceptedOuterTen source",identical([...s.matchAll(/^set_option .+$/gm)].map(m=>m[0]),[...x.accepted_outerten.matchAll(/^set_option .+$/gm)].map(m=>m[0])));
 const iv=verifyJournal(x.inverse);
 ck("Four complete creation inverses with exact source/API/type/audit bodies",iv.length===4&&x.inverse.files.every(f=>f.before===""&&f.stages.length===1)&&identical(x.inverse.files.map(f=>f.after),[s,x.api_source,x.types_source,x.audit]));
 ck("Whole donor and both reused declarations preserved in inverse",x.inverse.private_reuse.donor_source===x.donor&&x.inverse.private_reuse.donor_source_git_blob===gitBlob(x.donor)&&identical(x.inverse.private_reuse.reused_declarations,helpers));
 ck("Existing algebra and new NG result clearly separated",a.existing_argument_reuse.attribution.includes("not new first-two-column algebra")&&a.new_refinement.includes("Only the exact NG profiles")&&x.novelty.status==="EXISTING_G_ARGUMENT_REUSED_NEW_NG_PROFILE_SCOPE");
 ck("Scope source-only, no occurrence/global/census credit",a.status==="SOURCE_ONLY_NATIVE_PENDING"&&a.native_status==="PENDING"&&a.new_scalar_census_queries===0&&a.compiler_invocations===0&&a.scope.includes("No actual196 occurrence")&&a.scope.includes("global exclusion"));
 return{schema:"p196-ten-thirteen-incoming-profiles-author-mechanical-v1",status:"PASS",check_count:checks.length,checks,complete_inverses:iv,reused_helper_identities:helpers.map(v=>({name:v.name,git_blob:v.git_blob})),full_public_types:a.endpoints.map(e=>e.full_public_type),complete_profile_definition:def,displayed_cell_consistency:displayed,displayed_cell_consistency_scope:"Only four listed profiles/16 explicit cells; no unknown-state enumeration or uniqueness claim from computation. The full Lean source supplies the necessary-profile implication.",execution:{javascript_source_checks:true,lean_execution:false,python_execution:false,new_census_queries:0,provider_acquisitions:0,ref_changes:0}};
}
return verifyTenThirteen(input);
})