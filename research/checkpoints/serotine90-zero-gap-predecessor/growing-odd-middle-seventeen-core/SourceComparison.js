"use strict";
function reviewGrowingOddMiddleSeventeen436(I,U) {
 const obs=[],b=r=>I.pool[I.roles[r]].body,j=r=>JSON.parse(b(r));
 const mark=(id,ok,evidence)=>obs.push({id,status:ok?"PASS":"FAIL",evidence});
 const ident=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const eq=(a,c)=>a.bytes===c.bytes&&a.computed_git_blob===c.computed_git_blob&&a.sha256===c.sha256;
 try {
  const s=b("source"),a=b("audit"),f=b("foundation"),m=j("map"),v=j("inverse");
  const at=s.indexOf("theorem growing_odd_middle_seventeen"),co=s.indexOf(" :\n",at),pr=s.indexOf(" := by",co);
  if(at<0||co<0||pr<0)throw Error("Public declaration boundary");
  const args=s.slice(at+"theorem growing_odd_middle_seventeen".length,co),result=s.slice(co+3,pr),proof=s.slice(pr+7,s.indexOf("\n#print axioms ",pr));
  const has=x=>proof.includes(x);
  const sk=s.indexOf("private theorem odd_middle_seventeen_scalar"),sr=s.indexOf(" :\n",sk),sp=s.indexOf(" := by",sr);
  const scalarResult=s.slice(sr+3,sp);
  mark("01-whole-bodies",Object.entries(I.pool).every(([k,w])=>k===w.record.computed_git_blob&&eq(ident(w.body),w.record)),"Eight complete direct bodies authenticated.");
  mark("02-selected-source-audit",I.roles.source==="f4db2c7ca855adc1c6a0ee4682b2ca07ac319856"&&I.roles.audit==="9dcdc16287412e7801abfc53d27fdb3b164a04f6","Exact first frozen pair.");
  mark("03-sole-foundation-import",JSON.stringify(s.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import P196.Direct196Nongrowth.Foundation"]),"No classifier or extra module import.");
  mark("04-full-eight-header",args===m.header&&JSON.stringify(m.public_arguments)===JSON.stringify(["q","N","j","hq","hN","hj","hGrow","hTarget"]),"Exact unspecialized full8 order.");
  mark("05-complete-public-result",result===m.result&&result.startsWith("    carry q (j-1)≤1 ∧"),"Common bound and all four correlated rows.");
  mark("06-six-nat-helper",s.includes("private theorem odd_middle_seventeen_scalar (z x p c0 c1 c2 : Nat)")&&s.includes("(hEven : x%2=0)")&&s.includes("(h2 : c2=(z+c1)/10)"),"Six Nat values, current parity and exact third recurrence retained.");
  mark("07-only-first-p-fixed",(scalarResult.match(/p=0/g)||[]).length===1&&!/p=1/.test(scalarResult)&&(scalarResult.match(/ ∨/g)||[]).length===3,"Three later phases do not fix p.");
  mark("08-row-one",scalarResult.includes("(z=9 ∧ x=8 ∧ p=0 ∧ c0=0 ∧ c1=0 ∧ c2=0)"),"Exact9/8 row.");
  mark("09-row-two",scalarResult.includes("(z=18 ∧ x=8 ∧ c0=1 ∧ c1=0 ∧ c2=1)"),"Exact18/8 row, p absent.");
  mark("10-row-three",scalarResult.includes("(z=8 ∧ x=18 ∧ c0=0 ∧ c1=1 ∧ c2=0)"),"Exact8/18 row, p absent.");
  mark("11-row-four",scalarResult.includes("(z=17 ∧ x=18 ∧ c0=1 ∧ c1=1 ∧ c2=1)"),"Exact17/18 row, p absent.");
  mark("12-center-parity-api",f.includes("(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)")&&has("hq.2.2.2.2 j hjN hCenter.symm"),"Actual Admissible center field, correct equality orientation.");
  mark("13-same-symmetric-neighbor",has("simpa only [hMirrorNext] using hq.2.2.2.1 (j+1) hNextN"),"Same q(j+1)=q(j-1).");
  mark("14-three-carry-sites",["(j-1) hPrevN","j hjN","(j+1) hNextN"].every(x=>has("folded_carry_transition q N "+x+" hq.2.2.2.1"))&&(proof.match(/folded_carry_transition/g)||[]).length===3,"Only first projections at the three exact columns.");
  mark("15-previous-carry-index",has("simpa only [hPrevSucc] using")&&s.includes("N-j=j+1 ∧ N-j+1=j+2 ∧ j-1+1=j"),"Natural subtraction is explicitly repaired before using c0.");
  mark("16-third-carry-rewrite",has("change carry q (j+2)=(q (j+1)+carry q (j+1))/10 at he")&&has("simpa only [hNext] using he"),"c2 uses the symmetric z, not an unrelated coefficient.");
  mark("17-exact-growing-interior",f.includes("theorem next_column_overflow_interior (q : Nat → Nat) (L i : Nat)")&&has("next_column_overflow_interior q N j\n    hj0 hjN hq.2.2.2.1 hGrow"),"One existing Foundation growing equation with complete ordered operands.");
  mark("18-reflected-indices",has("rw [hTarget,hReflectNext,hReflect] at hBalance"),"17 target, N-j+1 andN-j are rewritten in that order.");
  mark("19-scalar-operands",has("(q (j-1)) (q j) (carry q (j-1))\n    (carry q j) (carry q (j+1)) (carry q (j+2))")&&has("hp hEven h0 h1 h2 hBalance"),"Six actual scalar values and all eight premises passed.");
  mark("20-common-carry-bound",has("carry_bounded q N hq.2.2.1 (j-1) (Nat.le_of_lt hPrevN)")&&has("exact ⟨hp,odd_middle_seventeen_scalar"),"p≤1 returned for every phase.");
  mark("21-two-private-helpers",(s.match(/^private theorem /gm)||[]).length===2&&s.includes("private theorem odd_middle_indices (N j : Nat)")&&!/\bomega\b/.test(proof),"Two small helpers and solver-free public assembly.");
  mark("22-full-imported-audit",a.includes("example"+args+" :\n"+result+" :=\n  growing_odd_middle_seventeen q N j hq hN hj hGrow hTarget"),"Literal complete full8 example.");
  mark("23-query-no-admission",a.includes("#print axioms P196.Direct196Nongrowth.GrowingOddMiddleSeventeen.growing_odd_middle_seventeen")&&!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom /m.test(s),"Exact public query; no admission syntax.");
  mark("24-first-before-comparison",j("first").source.body===s&&j("first").audit.body===a&&j("first").comparison_dispatches===0,"Complete first pair fixed before the new comparison.");
  mark("25-forward-inverse",v.pairs.every(x=>{let t=v.pool[x.before.computed_git_blob].body;for(const z of x.stages){if(t.slice(z.position,z.position+z.removed.length)!==z.removed)return false;t=t.slice(0,z.position)+z.inserted+t.slice(z.position+z.removed.length);}return t===v.pool[x.after.computed_git_blob].body;}),"Both complete creation directions.");
  mark("26-reverse-inverse",v.pairs.every(x=>{let t=v.pool[x.after.computed_git_blob].body;for(const z of [...x.stages].reverse()){if(t.slice(z.position,z.position+z.inserted.length)!==z.inserted)return false;t=t.slice(0,z.position)+z.removed+t.slice(z.position+z.inserted.length);}return t===v.pool[x.before.computed_git_blob].body;}),"Both reverse directions recover empty targets.");
  mark("27-manual-and-history",j("manual").topics.length===13&&j("history").source_versions.length===1&&j("history").source_corrections===0&&j("history").native===0,"Thirteen manual topics, one source version, no native/classifier replay.");
  return{schema:"p196-growing-odd-middle-seventeen-source-result-v1",status:obs.every(x=>x.status==="PASS")?"PASS_SOURCE_COMPARISON_ONLY":"FAIL_SOURCE_COMPARISON",observations:obs,pass:obs.filter(x=>x.status==="PASS").length,fail:obs.filter(x=>x.status==="FAIL").length,complete:true,selected:I.selected,qualification:"Literal/source comparison only, not Lean/native verification."};
 }catch(e){return{schema:"p196-growing-odd-middle-seventeen-source-result-v1",status:"ERROR",observations:obs,pass:obs.filter(x=>x.status==="PASS").length,fail:obs.filter(x=>x.status==="FAIL").length,complete:false,error:String(e?.stack||e),selected:I.selected};}
}
