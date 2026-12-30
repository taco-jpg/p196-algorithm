function authorGuarded598(I,H,R,expand){
const checks=[];function add(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),defs={Canonical:R.defFrom(I.canonical,"Canonical")},norm=a=>R.normalizer(defs)(a);
const src=expand(R.strip(I.source.body)),aud=expand(R.strip(I.audit.body));
const names=["actual_five_nine_eight_same_two_step_predecessors","actual_five_nine_eight_both_one_impossible"],arities=[10,6];
for(let k=0;k<2;k++){const s=R.declaration(src,names[k]),a=R.declaration(aud,names[k]+"_literal");add(names[k]+" exact full arity",s.groups.length===arities[k]&&a.groups.length===arities[k]);for(let j=0;j<arities[k];j++)add(names[k]+" input "+j,s.groups[j].name===a.groups[j].name&&eq(norm(s.groups[j].ast),norm(a.groups[j].ast)));add(names[k]+" full result",eq(norm(s.resultAst),norm(a.resultAst)));}
const current=R.declaration(src,names[0]),parent=R.declaration(expand(R.strip(I.parent.body)),"actual_five_nine_eight_flat_predecessor");
add("exact ten original598 input types",parent.groups.length===10&&parent.groups.every((g,j)=>g.name===current.groups[j].name&&eq(norm(g.ast),norm(current.groups[j].ast))));
add("only exact accepted598 import",eq(I.source.body.match(/^import .*$/gm),["import P196.Direct196Nongrowth.Earlier000FiveNineEightFlatPredecessor"]));
add("complete six-column guard retained",I.source.body.includes("(hp : wordPrefix (columnSum d L) 6=[5,9,8,9+5*a,14-a,10*a+5*z])"));
add("accepted598 supplier once in public proof",(current.body.match(/Earlier000FiveNineEightFlatPredecessor\.actual_five_nine_eight_flat_predecessor/g)||[]).length===1);
add("same second predecessor selected once in public proof",(current.body.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===1);
add("positive time and same temporal indices explicit",current.body.includes("actual_width_four_positive (t-1) L e")&&current.body.includes("have timeBound : 2≤t")&&current.body.includes("show (t-1)-1=t-2 by omega"));
add("same e f and original first edge retained",current.body.includes("⟨timeBound,bitSum,e,f,canE,flatE,mapE,relation,canF,grow,mapF,good,head⟩"));
add("actual second growing width derived internally",current.body.includes("have predecessorWidth : K=L-1")&&current.body.includes("change carry q K=1 at grow")&&current.body.includes("subst K"));
add("actual11/16 exclusion supplier reused",I.source.body.includes("actual_eleven_seven_port_zero s K z f (by omega) hz canonical firstTwo"));
add("existing exact scalar balance reused",I.source.body.includes("Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance"));
add("source four queries",eq(I.source.body.match(/^#(?:check|print axioms).*$/gm),names.flatMap(n=>["#check "+n,"#print axioms "+n])));
add("audit four queries",eq(I.audit.body.match(/^#(?:check|print axioms).*$/gm),names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
add("no shortcut or linter weakening",!/\b(sorry|admit|native_decide|by_contra)\b|^\s*axiom\b|set_option\s+linter/m.test(R.strip(I.source.body+"\n"+I.audit.body)));
add("strict options present",I.source.body.includes("set_option autoImplicit false")&&I.source.body.includes("set_option Elab.async false"));
add("source whole fingerprint",eq(H(I.source.body),I.source.pin));
add("audit whole fingerprint",eq(H(I.audit.body),I.audit.pin));
add("12 current closed inverse tables passed",I.closed.length===12&&I.closed.every(x=>x.pass));
const signatures=["theorem actual_width_four_positive","theorem growing_four_frame","theorem nongrowing_prefix"];
for(const x of signatures)add("retained API "+x,I.structure.body.includes(x));
for(const x of["theorem actual_mem_prefixPredecessors","theorem actual_overflowTail"])add("retained API "+x,I.actualPrefix.body.includes(x));
add("actual predecessor predicate remains original Canonical",I.foundation.body.replace(/\s+/g," ").includes(I.canonical.replace(/\s+/g," ")));
return checks;
}