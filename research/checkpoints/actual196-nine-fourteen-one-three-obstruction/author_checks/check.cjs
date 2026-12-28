"use strict";
function check(I,H){
 const checks=[],C=(name,value)=>checks.push({name,pass:!!value}),J=p=>JSON.parse(I.files[p]),
 eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),
 pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),
 A=J("API_BINDINGS.json"),D=J("DEPENDENCY_BINDING.json"),E=J("SOURCE_DELTA.json"),
 K=J("CHAIN.json"),S=J("SOURCE_STATUS.json"),
 source=I.files["sources/NineFourteenOneThreeObstruction.lean.txt"],
 audit=I.files["sources/ImportedAudit.lean.txt"];
 C("actual immutable core",I.actual_core.sha===I.core&&/^[a-f0-9]{40}$/.test(I.core));
 C("source-only status",S.status==="SOURCE_ONLY_UNCOMPILED"&&S.native_acceptance===false&&S.original196==="UNDECIDED");
 C("source pin",pin(H(source),S.source)&&pin(H(source),E.source));
 C("audit pin",pin(H(audit),S.audit)&&pin(H(audit),E.audit));
 C("core complete readbacks",I.whole_read.length===8);
 for(const r of I.whole_read)C("whole:"+r.path,r.complete&&pin(H(I.files[r.path]),r));
 C("only accepted foundation import",eq(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 C("accepted import route",D.accepted_imports.length===1&&D.accepted_imports[0].module==="P196.Foundations.LychrelDigitSums"&&D.pending_module_imports.length===0);
 C("foundation source authentication",pin(H(I.foundation),D.ordinary_foundation_read));
 C("admissible positive outer",I.foundation.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧"));
 for(const n of ["numeric196_width_bounds","representation_next","canonical_admissible","decimalLength_of_canonical"])C("foundation interface:"+n,I.foundation.includes("theorem "+n));
 C("no failed private scalar",!source.includes("two_eleven_growing_second_scalar"));
 const stripped=source.replace(/\/\*[\s\S]*?\*\//g,"").replace(/--[^\n]*/g,"");
 C("no proof placeholder or unverified axiom",!/(?:\bsorry\b|\badmit\b|\baxiom\s|\bunsafe\b|\bimplemented_by\b|\bnative_decide\b)/.test(stripped));
 const decl=[...source.matchAll(/^(?:private )?(?:def|theorem) ([^\s:(]+)/gm)].map(m=>m[1]);
 C("all39 declarations",decl.length===39&&new Set(decl).size===39);
 const pubs=[...source.matchAll(/^theorem ([^\s:(]+)([\s\S]*?):= by/gm)];
 C("six public endpoints",pubs.length===6&&A.endpoints.length===6&&A.explicit_imported_types===6&&A.full_type_count===6);
 C("namespace closed",source.endsWith("end "+A.module+"\n"));
 C("audit imports exact module",audit.startsWith("import "+A.module+"\n"));
 for(const[n,m]of Object.entries(D.literal_donors))C("donor authenticated:"+n,pin(H(I.donors[n]),m));
 C("literal helper count",Object.keys(E.literal_private_helpers).length===21);
 for(const[n,m]of Object.entries(E.literal_private_helpers)){
  const body=I.literal_blocks[n].body.trimEnd()+"\n";
  C("literal donor body:"+n,I.donors[m.donor].includes(body.trimEnd()));
  C("literal current body:"+n,source.includes(body));
  C("literal body pin:"+n,pin(H(body),m.pin));
 }
 const ex=[...audit.matchAll(/^example([\s\S]*?):= by\n  exact ([^\n]+)\n/gm)];
 C("six explicit imported callers",ex.length===6);
 const expectedCounts=[8,9,9,9,9,13];
 for(let i=0;i<pubs.length;i++){
  const p=pubs[i],n=A.module+"."+p[1],raw=p[2],args=A.argument_order[n];
  C("endpoint order:"+i,A.endpoints[i]===n);
  C("complete raw public:"+n,A.raw_public_types[n]===raw);
  C("complete raw expanded:"+n,A.raw_expanded_types[n]===raw);
  C("complete trimmed public:"+n,A.full_public_types[n]===raw.trim());
  C("complete trimmed expanded:"+n,A.full_expanded_types[n]===raw.trim());
  C("audit exact raw type:"+n,ex[i][1]===raw);
  C("audit exact caller:"+n,ex[i][2]===n+" "+args.join(" "));
  C("argument count:"+n,args.length===expectedCounts[i]&&A.explicit_argument_counts[n]===expectedCounts[i]);
  C("axiom request:"+n,audit.includes("#print axioms "+n+"\n"));
 }
 C("all4 maps complete",["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"].every(k=>eq(Object.keys(A[k]),A.endpoints)));
 C("three exact NG edges",eq(K.nongrowing_edges,[
  {target:[9,14,1,3],predecessor:[4,17,0,1],low:[0,0,1,0,0],high:[0,1,0,0,1]},
  {target:[4,17,0,1],predecessor:[2,8,10,0],low:[0,0,0,1,0],high:[0,0,1,0,0]},
  {target:[2,8,10,0],predecessor:[1,4,5,0],low:[0,0,0,0,0],high:[0,0,0,0,0]}]));
 C("four growing exclusions",K.growing_exclusions.length===4);
 C("no repeated numerical or native execution",K.numerical_census_runs===0&&K.native_invocations===0);
 C("four actual SAME predecessors",(source.match(/actual_predecessor k W d hk hcanon hW/g)||[]).length===4);
 C("three exact same-width joins",(source.match(/simpa only \[nextWidth,if_pos hng\] using hnext/g)||[]).length===3);
 C("actual chain1",source.includes("actual196_not_one_four_five_zero (k-1) L p hcanP (by omega) hp0 hp1 hp2 hp3"));
 C("actual chain2",source.includes("actual196_not_two_eight_ten_zero (k-1) L p hcanP (by omega) hp0 hp1 hp2 hp3"));
 C("actual chain3",source.includes("actual196_not_four_seventeen_zero_one (k-1) L p hcanP (by omega) hp0 hp1 hp2 hp3"));
 C("terminal positive source outer",source.includes("have hpositive := ha.2.1"));
 C("cut retains other bit alternatives",A.full_public_types[A.endpoints[5]].endsWith("a = 1 ∨ v = 1"));
 C("wrong accepted public target not applied",!source.includes("exact P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile.")&&!source.includes("exact P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile."));
 C("six new scalar declarations",["ng_zero_one_zero","ng_one_zero_one","growing_one_four_second","growing_one_four_five_third","growing_two_eight_ten_third","zero_after_affine_middle_impossible"].every(n=>decl.includes(n)));
 return {schema:"p196-nine-fourteen-one-three-author-check-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,qualification:"Source/identity checks only; native Lean acceptance remains pending."};
}
module.exports={check};
