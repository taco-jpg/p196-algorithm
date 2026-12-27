"use strict";
function run(I) {
 const B=I.base_inputs,H=new Function(B.hash_helper.content+";return{utf8,sha256,gitBlob}")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const J=JSON.stringify,checks=[];
 const check=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id+": "+J(detail));};
 const eq=(id,x,y)=>check(id,J(x)===J(y),{actual:x,expected:y});
 eq("complete-prior-inputs",pin(JSON.stringify(B,null,2)+"\n").git_blob,"409063d2bda506abbf93acc8863d8fddcf48de2c");
 eq("pending-selected-source-pin",pin(I.selected_source.content),I.selected_source.pin);
 eq("pending-selected-source-original",I.selected_source.pin.git_blob,"19929bb7cc53ec267ce96445406497d4b86de8dd");
 const P=JSON.parse(B.bodies.prior_numeric_review.content),D=JSON.parse(B.bodies.conditional18.content);
 eq("fixed-eighteen",P.histories.length,18);
 const reverse=n=>{let r=0n;while(n){r=10n*r+n%10n;n/=10n;}return r;};
 const digits=n=>n.toString().split("").reverse().map(Number);
 const from=ds=>ds.reduce((a,x,i)=>a+BigInt(x)*10n**BigInt(i),0n);
 const state=n=>{const ds=digits(n),L=ds.length,q=ds.map((x,i)=>x+ds[L-1-i]),c=[0];for(let i=0;i<L;i++)c.push(Math.floor((q[i]+c[i])/10));return{integer:n.toString(),width:L,digits:ds,q,c,overflow:c[L]};};
 const eight=(s,v)=>s.c.slice(v,v+4).concat([0,1,2,3].map(j=>s.c[s.width-v-j]));
 const oldEight=(s,v)=>s.carry.slice(v,v+4).concat([0,1,2,3].map(j=>s.carry[s.width-v-j]));
 const originals=new Set(P.histories.map(x=>x.states[0].integer)),cache=new Map(),records=[];
 let allSteps=0;
 for(let index=0;index<18;index++){
  const old=P.histories[index],target=D.results[Math.floor(index/6)].targets[index%6],hd=old.states[0].digits_least_significant_first;
  const operations=[];
  for(let pos=5;pos<=Math.floor((hd.length-1)/2);pos++)for(const delta of [-1,1])
   if(0<=hd[pos]+delta&&hd[pos]+delta<=9)operations.push({kind:"unit_substitution",pos,delta});
  for(const inserted of [0,1])operations.push({kind:"central_insertion",pos:Math.floor(hd.length/2),inserted});
  for(const op of operations){
   const id="history-"+index+"-"+op.kind+"-"+op.pos+"-"+(op.delta??op.inserted);
   const ds=hd.slice();
   if(op.kind==="unit_substitution")ds[op.pos]+=op.delta;else ds.splice(op.pos,0,op.inserted);
   const value=from(ds),valueText=value.toString();
   check(id+"-valid-digits",ds.every(x=>x>=0&&x<=9),{operation:op});
   check(id+"-different-from-every-original",!originals.has(valueText),valueText);
   check(id+"-single-edit",
    op.kind==="unit_substitution"?
     ds.length===hd.length&&ds.filter((x,j)=>x!==hd[j]).length===1&&Math.abs(ds[op.pos]-hd[op.pos])===1:
     ds.length===hd.length+1&&J(ds.slice(0,op.pos).concat(ds.slice(op.pos+1)))===J(hd),
    op);
   let states=cache.get(valueText),reused=!!states;
   if(!states){
    states=[];let n=value;
    for(let j=0;j<=12;j++){states.push(state(n));if(j<12)n+=reverse(n);}
    cache.set(valueText,states);allSteps+=12;
   }
   const numeric=states.every(s=>reverse(BigInt(s.integer)).toString()===BigInt(s.integer.split("").reverse().join("")).toString()&&from(s.digits).toString()===s.integer);
   const folded=states.slice(0,12).every((s,j)=>{
    const emitted=s.q.map((x,k)=>(x+s.c[k])%10);
    if(s.overflow)emitted.push(s.overflow);
    return J(emitted)===J(states[j+1].digits)&&s.width+s.overflow===states[j+1].width&&
      s.q.every((x,k)=>(x+s.c[k])%10+10*s.c[k+1]===x+s.c[k]);
   });
   const admissible=states.every(s=>s.q[0]>0&&s.q.every((x,j)=>x<=18&&x===s.q[s.width-1-j])&&
    (s.width%2===0||s.q[(s.width-1)/2]%2===0)&&s.c.every(x=>x===0||x===1));
   check(id+"-all-thirteen-numeric-state-checks",numeric,"Division reversal, string reversal, digit realization.");
   check(id+"-all-twelve-folded-transitions",folded,"Emitted digits, width, and every column balance.");
   check(id+"-all-word-admissibility-checks",admissible,"Actual positive symmetric bounded words; center parity; bit carries.");
   const v=old.same_v,G=states[1],F=states[2],A=states[3],U=states[5],Q=states[8],S=states[9],Z=states[10],W=states[11],L=U.width;
   const retained={
    six_prefixes:old.states.every((s,j)=>J(s.columns.slice(0,6))===J(states[j].q.slice(0,6))),
    G_profile:J(G.q.slice(v,v+3))===J(target.G_columns),
    G_eight_carries:J(eight(G,v))===J(oldEight(old.states[1],v)),
    F_previous_and_triple:J(F.q.slice(v-1,v+3))===J(old.states[2].columns.slice(v-1,v+3)),
    F_eight_carries:J(eight(F,v))===J(oldEight(old.states[2],v)),
    A_eleven_seventeen_zero:J(A.q.slice(v,v+3))==="[11,17,0]",
    A_eight_carries:J(eight(A,v))===J(oldEight(old.states[3],v)),
    older_clock:J(states.slice(0,5).map(x=>x.overflow))==="[0,0,1,1,1]",
    current_clock:J(states.slice(5,11).map(x=>x.overflow))==="[0,0,0,1,0,0]"
   };
   const allRetained=Object.values(retained).every(Boolean),edges=[],certificates=[];
   for(let s=0;s<Q.width;s++){
    const prev=Math.max(0,s-1);
    if(Q.q[prev]===9&&[10,11,14].includes(Q.q[s]))edges.push({selected:s,previous:Q.q[prev],current:Q.q[s]});
   }
   if(retained.current_clock)for(let s=0;s<L;s++)for(let k=0;k<=s;k++){
    const prev=Math.max(0,s-1);
    if(Q.q[prev]===9&&[10,11,14].includes(Q.q[s])&&
     Q.c[s]===0&&Q.c[L-prev]===1&&S.c[s]===1&&S.c[L+1-s]===0&&
     Z.c[s]===1&&Z.c[L+1-s]===0&&Q.q.slice(k,s).every(x=>x===9))certificates.push({k,selected:s});
   }
   records.push({index,operation:op,old_H:old.states[0].integer,new_H:valueText,reused,retained,all_retained:allRetained,
    current_value:U.integer,L,v,G_triple:G.q.slice(v,v+3),G_eight_carries:eight(G,v),
    F_block:F.q.slice(v-1,v+3),F_eight_carries:eight(F,v),A_block:A.q.slice(v,v+3),A_eight_carries:eight(A,v),
    U10:U.q[10],Q5:Q.q[5],Q11:Q.q[11],edges,certificates,
    seventh_palindrome:reverse(BigInt(states[12].integer)).toString()===states[12].integer,
    first_W_violation:{index:W.q.findIndex(x=>x>9),value:W.q.find(x=>x>9)}});
  }
 }
 const unit=records.filter(x=>x.operation.kind==="unit_substitution"),insert=records.filter(x=>x.operation.kind==="central_insertion");
 eq("unit-substitution-count",unit.length,162);
 eq("unit-retained-count",unit.filter(x=>x.all_retained).length,12);
 eq("unit-retained-edge-count",unit.filter(x=>x.all_retained&&x.edges.length).length,0);
 eq("insertion-count",insert.length,36);
 eq("insertion-retained-count",insert.filter(x=>x.all_retained).length,16);
 const positive=insert.filter(x=>x.all_retained&&x.edges.length);
 eq("one-positive-insertion",positive.length,1);
 const chosen=positive[0],states=cache.get(chosen.new_H),old=P.histories[chosen.index];
 eq("chosen-operation",{index:chosen.index,...chosen.operation},{index:6,kind:"central_insertion",pos:12,inserted:0});
 eq("chosen-local-certificates",chosen.certificates,[{k:12,selected:13},{k:13,selected:13}]);
 eq("chosen-new-H",chosen.new_H,"4929664912790100090007050");
 eq("chosen-current",chosen.current_value,"1069250207082807290711942970");
 eq("chosen-G",chosen.G_triple,[3,4,15]);
 eq("chosen-F",chosen.F_block,[13,7,9,10]);
 eq("chosen-A",chosen.A_block,[11,17,0]);
 check("chosen-all-nine-retention-tests",Object.values(chosen.retained).every(Boolean),chosen.retained);
 eq("chosen-missing-actual-guards",[chosen.U10,chosen.Q5,chosen.Q11],[9,14,6]);
 eq("chosen-no-seventh-palindrome",chosen.seventh_palindrome,false);
 const Q=states[8],S=states[9],Z=states[10],L=states[5].width;
 const entry=[12,13].map(k=>({k,previous_Q:Q.q[k-1],current_Q:Q.q[k],
  cuts:[Q.c[k],Q.c[L-(k-1)],S.c[k],S.c[L+1-k],Z.c[k],Z.c[L+1-k]]}));
 eq("strict-start-entry-mismatch",entry[0],{k:12,previous_Q:6,current_Q:9,cuts:[0,0,1,1,1,1]});
 eq("selected-exit-cuts",entry[1],{k:13,previous_Q:9,current_Q:11,cuts:[0,1,1,0,1,0]});

 const list=x=>"["+x.join(",")+"]";
 const cs=(fn,W,v)=>list([0,1,2,3].map(j=>"carry "+fn+" "+(v+j)).concat([0,1,2,3].map(j=>"carry "+fn+" ("+W+"-"+(v+j)+")")));
 const decls=[
  "let H : Nat := "+chosen.new_H,"let G := orbit H 1","let F := orbit H 2","let A := orbit H 3","let E := orbit H 4",
  "let N : Nat := "+chosen.current_value,
  "let h := columnSum (decimalDigit H) 25","let g := columnSum (decimalDigit G) 25",
  "let f := columnSum (decimalDigit F) 25","let a := columnSum (decimalDigit A) 26",
  "let e := columnSum (decimalDigit E) 27","let u := columnSum (decimalDigit N) 28",
  "let T := nextColumns u 28","let R := nextColumns T 28","let Q := nextColumns R 28","let S := nextColumns Q 28","let Z := nextColumns S 29"];
 const props=[
  "H = ("+old.states[0].integer+" / 10^12) * 10^13 + "+old.states[0].integer+" % 10^12",
  "orbit H 5 = N",
  ...["h","g","f","a","e","u"].map((x,j)=>list(Array.from({length:6},(_,i)=>x+" "+i))+" = "+list(old.states[j].columns.slice(0,6))),
  "[g 8,g 9,g 10] = [3,4,15]",cs("g",25,8)+" = "+list(eight(states[1],8)),
  "[f 7,f 8,f 9,f 10] = [13,7,9,10]",cs("f",25,8)+" = "+list(eight(states[2],8)),
  "[a 8,a 9,a 10] = [11,17,0]",cs("a",26,8)+" = "+list(eight(states[3],8)),
  "[carry h 25,carry g 25,carry f 25,carry a 26,carry e 27,carry u 28,carry T 28,carry R 28,carry Q 28,carry S 29,carry Z 29] = [0,0,1,1,1,0,0,0,1,0,0]",
  "selectedCertificate Q 28 12 13","¬ Palindrome (orbit N 7)","[u 10,Q 5,Q 11] = [9,14,6]"];
 const mod=I.module,name=I.endpoint;
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const opens="open DecimalDigits FoldedDecimal Lychrel196\nopen P196.Direct196Nongrowth.ConditionalEighteenSelectedObstruction\n\n";
 const body=decls.map(x=>"    "+x+"\n").join("")+"    "+props.join(" ∧\n    ");
 const header="theorem "+name+" :\n"+body;
 const proof="by\n  dsimp only\n  refine ⟨"+props.map((_,i)=>i===15?"?_":"by decide").join(",")+"⟩\n  unfold selectedCertificate\n  refine ⟨by decide,by decide,by decide,by decide,by decide,\n    by decide,by decide,by decide,by decide,by decide,?_⟩\n  intro i hStart hEnd\n  have hi : i=12 := by omega\n  subst i\n  decide\n";
 const source="import P196.Direct196Nongrowth.ConditionalEighteenSelectedObstruction\n\n"+options+opens+"namespace "+mod+"\n\ndef decimalDigit (n i : Nat) : Nat := n / 10^i % 10\n\n"+header+" := "+proof+"\nend "+mod+"\n";
 const expandedCertificate=
  "(12≤13 ∧ 13<28 ∧ (Q 13=10 ∨ Q 13=11 ∨ Q 13=14) ∧\n"+
  "      Q (13-1)=9 ∧ carry Q 13=0 ∧ carry Q (28-(13-1))=1 ∧\n"+
  "      carry S 13=1 ∧ carry S (28+1-13)=0 ∧\n"+
  "      carry Z 13=1 ∧ carry Z (28+1-13)=0 ∧\n"+
  "      (∀ p, 12≤p → p<13 → Q p=9))";
 let auditBody=body.replace("selectedCertificate Q 28 12 13",expandedCertificate);
 auditBody=auditBody.replace(/\(decimalDigit ([HGFAEN])\)/g,"(fun i => $1 / 10^i % 10)");
 const audit="import "+mod+"\n\n"+options+opens+"open "+mod+"\n\nexample :\n"+auditBody+" := by\n  exact "+mod+"."+name+"\n\n#print axioms "+mod+"."+name+"\n";
 eq("source-exact-draft-pin",pin(source).git_blob,"ff93fbe00f0a44faaf5fe0235ee7e433f7cf065c");
 eq("full-closed-claim-count",props.length,18);
 eq("one-public-source-endpoint",(source.match(/^theorem /gm)||[]).length,1);
 eq("one-audit-example",(audit.match(/^example /gm)||[]).length,1);
 eq("one-axiom-query",(audit.match(/^#print axioms /gm)||[]).length,1);
 check("audit-complete-selected-definition",!auditBody.includes("selectedCertificate")&&auditBody.includes("∀ p, 12≤p → p<13 → Q p=9"),"All six cuts and earlier prefix expanded.");
 check("audit-decimal-digit-definition-expanded",!auditBody.includes("decimalDigit"),"All six numeric digit functions expanded.");
 check("no-holes-custom-axioms-or-native",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(source),"Standard kernel decisions and one bounded omega equality.");
 check("public-source-does-not-assert-orbit196",!source.includes("orbit 196"),"Actual numeric H-to-N finite equality only.");
 check("source-status-remains-pending",I.native===0&&I.status==="SOURCE_ONLY_UNCOMPILED_CANDIDATE",I.status);
 const meta={
  module:mod,status:I.status,full_endpoint_count:1,public_argument_count:0,closed_conjuncts:18,
  imports:["P196.Direct196Nongrowth.ConditionalEighteenSelectedObstruction"],
  source_only_dependencies:[{packet:"0847a0e8776159f0c799ff0cbc67d463c808afbc",source:I.selected_source.pin.git_blob,role:"Exact shared selectedCertificate definition; not an admitted native dependency."}],
  endpoint:{name,fully_qualified_name:mod+"."+name,argument_names:[],complete_public_header:header,complete_expanded_audit_type:"example :\n"+auditBody},
  source:pin(source),audit:pin(audit),native:0};
 const findings=[
  "Only explicit perturbations of the supplied eighteen H integers were evaluated; the old reachability construction was not rerun.",
  "The fixed-width test domain is one lower-half existing digit at positions5 through the lower center, changed by exactly1.",
  "All162 fixed-width unit variants are new; twelve preserve every recorded frame constraint and none creates a selected exit edge.",
  "The insertion test domain is exactly one central digit0 or1, giving36 new variants.",
  "Sixteen insertions preserve all six initial coefficients of H,G,F,A,E,U, SAMEv, G/F/A profiles and all eight carries per profile.",
  "All retained variants also preserve the older00111 and current000100 clock sequences.",
  "Exactly one retained insertion creates the necessary Q9-to11 edge: history6, one central zero at digit position12.",
  "The new H value is4929664912790100090007050; its fifth numeric iterate is1069250207082807290711942970.",
  "The SAME spatial blocks remain G=(3,4,15), F=(13,7,9,10), and A=(11,17,0).",
  "The complete local selected certificate holds for(k,selected)=(12,13) and(13,13), including every selected carry cut.",
  "At the strict startk12, the original mirrored entry premise previousQ9 and three reflected cuts fail; the complete entry theorem is not applicable.",
  "U10=9,Q5=14,Q11=6,L=28 and the nonpalindromic seventh iterate still fail the actual branch's additional requirements.",
  "UniformW-smallness also fails; the selected certificate alone is insufficient for the actual whole-parent branch.",
  "One insertion is the minimum positive edit count relative to an unchanged model, since the unchanged eighteen have no necessary edge.",
  "No exhaustive minimum over all edit metrics, all histories, upper-half replacement choices, or arbitrary insertions is asserted.",
  "The closed Lean witness retains eighteen conjuncts, the exact finite H-to-N numeric relation, six prefixes, three carry profiles, clocks, local certificate, and remaining failures.",
  "The full audit expands the decimal digit function and selected certificate; source and its shared-definition dependency remain uncompiled.",
  "No orbit196 occurrence, backwardJ/K ancestry, first-hit completion, recurrence, or native acceptance is claimed."
 ];
 const report={schema:"p196-fixed18-minimal-interior-perturbation-author-data-v1",status:"PASS_DATA_LEAN_PENDING",
  checks_passed:checks.length,checks_failed:0,findings_count:findings.length,findings,checks,
  source:pin(source),audit:pin(audit),base_inputs:pin(JSON.stringify(B,null,2)+"\n"),
  tested_variants:records.length,unique_new_H_values:cache.size,new_numeric_steps:allSteps,
  unit_counts:{tested:unit.length,retained:12,retained_with_edge:0},
  insertion_counts:{tested:insert.length,retained:16,retained_with_edge:1},
  chosen,chosen_entry_conditions:entry,complete_variant_records:records,
  execution:{kind:"Pure cloud JavaScript DATA",host:0,native:0,provider_originals:0,refs:0,old_model_search:0,old_models_rerun:0}};
 const witness={schema:"p196-one-zero-insertion-complete-numeric-witness-v1",record:chosen,entry_conditions:entry,
  initial_six_prefixes:states.slice(0,6).map((s,j)=>({row:["H","G","F","A","E","U"][j],old:old.states[j].columns.slice(0,6),current:s.q.slice(0,6)})),
  old_H_digits:old.states[0].digits_least_significant_first,new_H_digits:states[0].digits,
  thirteen_actual_states:states,source_status:I.status,native:0};
 const outputs={
  "ConditionalEighteenOneZeroInsertionWitness.lean.txt":source,"ImportedAudit.lean.txt":audit,
  "ENDPOINTS.json":JSON.stringify(meta,null,2)+"\n",
  "AUTHOR_DATA_REPORT.json":JSON.stringify(report,null,2)+"\n",
  "NUMERIC_WITNESS.json":JSON.stringify(witness,null,2)+"\n"};
 return{report,outputs,pins:Object.fromEntries(Object.entries(outputs).map(([k,v])=>[k,pin(v)]))};
}
if(typeof module!=="undefined")module.exports={run};
