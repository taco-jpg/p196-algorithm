"use strict";
function inspect(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")(),pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))}),checks=[];
 const ck=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);};
 for(const[k,x]of Object.entries(input.sources))ck("source-pin-"+k,["bytes","sha256","git_blob"].every(z=>pin(x.raw)[z]===x.pin[z]),x.pin);
 const S=input.sources.group3.raw,F=input.sources.Foundation.raw;
 ck("existing-six-cut",S.includes("carry x 6 = 0 ∧ backCarry x P 5 = 1 ∧\n    backCarry x P 6 = 1 ∧ backOutput x P 5 = 0"),"Exact private growing_four_nine_cut result.");
 ck("six-emission",S.includes("nextColumns q L 6 = output q 6 + backOutput q L 5"),"Actual growing emission at6.");
 ck("seven-emission",S.includes("nextColumns q L 7 = output q 7 + backOutput q L 6"),"Actual growing emission at7.");
 ck("actual-column-equations",F.includes("output q i + 10 * carry q (i + 1) = q i + carry q i")&&F.includes("backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)"),"Exact Foundation identities.");
 const rows=[];
 for(let i=0;i<input.original_states.length;i++){
  const st=input.original_states[i],w6=st.M6===3?2:3,x6=w6+10,low7=1,w7=st.WVS7[0],base=w7-(x6-10)-1;
  ck("corrected-base-"+i,base===input.corrected_bases[i]&&base===st.X_base7+1,{M6:st.M6,M7:st.M7,w6,x6,w7,old_base:st.X_base7,corrected_base:base});
  for(const b7 of[0,1]){
   const x7=base+9*b7,low8=Math.floor((x7+low7)/10),out7=(x7+low7)%10,backOut6=x6+b7-10,actualW7=out7+backOut6;
   const oldX7=st.X_base7+9*b7,oldOut7=(oldX7+low7)%10,oldW7=oldOut7+backOut6;
   const r={row:i,M6:st.M6,M7:st.M7,x6,lowX7:low7,backX6:1,backX7:b7,x7,lowX8:low8,outputX7:out7,backOutputX6:backOut6,actualW7,declaredW7:w7,oldX7,oldW7};
   rows.push(r);ck("corrected-growing-seven-"+i+b7,actualW7===w7&&low8===b7,r);
   ck("old-growing-seven-mismatch-"+i+b7,oldW7===w7-1&&oldW7!==w7,r);
   for(const b8 of[0,1])ck("corrected-back-step-"+i+b7+b8,Math.floor((x7+b8)/10)===b7,{x7,back8:b8,back7:b7});
  }
 }
 ck("new-bases-exact",JSON.stringify(input.corrected_bases)==="[2,3,3,4]",input.corrected_bases);
 const findings=[
 "The prior DATA program was executed faithfully on an incorrect four-state seed schema; the scope claim that all four were necessary actual X->W rows was wrong.",
 "The omitted lowX7=1 term shifts every recorded X7 matched base upward by1.",
 "The exact corrected bases are2/3/3/4, with the same X7=base+9*backX7 and lowX8=backX7 form.",
 "Every old listed X7 seed gives the growing W7 value one below its recorded W7, regardless of the free reflected bit.",
 "Original DATA/source/code/input/output artifacts remain immutable and retained.",
 "No corrected eighth-join counts or emptiness claims are made: the old producer was not replayed.",
 "The high27 proof, generic finite ray and new actual24 high attachment have no dependency on these DATA seeds.",
 "This is a bounded DATA erratum with exact actual-equation provenance, not a new Lean theorem or an actual-orbit realization."
 ];
 return {schema:"p196-older-seventh-x-base-erratum-v1",status:"CONFIRMED_DATA_SEED_ERROR_NO_LEAN_SOURCE_CHANGE",original:input.original,checks_count:checks.length,checks,findings_count:findings.length,findings,corrected_states:input.original_states.map((s,i)=>({...s,X_base7:input.corrected_bases[i]})),direct_substitutions:rows,old_producer_executed:false,new_join_executed:false,native_stages:0,source_mutations:0};
}
