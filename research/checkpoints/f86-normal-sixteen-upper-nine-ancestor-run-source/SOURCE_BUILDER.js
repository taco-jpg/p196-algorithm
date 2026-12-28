
function expandUpperRun(s) {
 const state=i=>"(A "+i+" = 9 ∧ carry A ("+i+" + 1) = 0 ∧ carry A (V - "+i+") = 1) ∧ P "+i+" = 9 ∧ carry P ("+i+" + 1) = 1 ∧ carry P (W - ("+i+" + 1)) = 0 ∧ U "+i+" = 9 ∧ T U L "+i+" = 9 ∧ R U L "+i+" = 9 ∧ Q U L "+i+" = 9 ∧ carry U "+i+" = 0 ∧ carry (T U L) "+i+" = 1 ∧ carry (R U L) "+i+" = 1 ∧ carry U (L - ("+i+" + 1)) = 1 ∧ carry (T U L) (L - ("+i+" + 1)) = 0 ∧ carry (R U L) (L - ("+i+" + 1)) = 0 ∧ (Q U L "+i+" = 9 ∧ carry (Q U L) "+i+" = 0 ∧ carry (Q U L) (L - "+i+") = 1 ∧ nextColumns (Q U L) L "+i+" = 9 ∧ carry (nextColumns (Q U L) L) "+i+" = 1) ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) "+i+" = 1";
 const future=i=>"carry (Q U L) "+i+" = 0 ∧ carry (Q U L) (L - "+i+") = 1 ∧ nextColumns (Q U L) L "+i+" = Q U L "+i+" % 10 ∧ carry (nextColumns (Q U L) L) "+i+" = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) "+i+" = 1 ∧ carry (nextColumns (Q U L) L) ((L + 1) - "+i+") = 0 ∧ ("+[9,10,11,14,15,16].map(n=>"Q U L "+i+" = "+n).join(" ∨ ")+")";
 s=s.replace(/UpperNineState A P U V W L (\([^)]*\)|[A-Za-z]\w*|\d+)/g,(_,i)=>"("+state(i)+")");
 s=s.replace(/FutureEntry \(Q U L\) L (\([^)]*\)|[A-Za-z]\w*|\d+)/g,(_,i)=>"("+future(i)+")");
 s=s.replace(/UpperMismatch A V (\([^)]*\)|[A-Za-z]\w*|\d+)/g,(_,i)=>"(A "+i+" = 9 ∧ carry A ("+i+" + 1) = 0 ∧ carry A (V - "+i+") = 1)");
 s=s.replace(/\bMatched A V (\([^)]*\)|[A-Za-z]\w*|\d+) (base|nextBase)/g,(_,i,b)=>"(A "+i+" = "+b+" + 9 * carry A (V - "+i+") ∧ carry A ("+i+" + 1) = carry A (V - "+i+"))");
 return s.replaceAll("Q U L","(nextColumns (nextColumns (nextColumns U L) L) L)").replaceAll("R U L","(nextColumns (nextColumns U L) L)").replaceAll("T U L","(nextColumns U L)");
}

function buildUpperNineAncestorRun(c,core,proof,appendix) {
 const module="NormalSixteenUpperNineAncestorRun",endpoint="same_u26_nine_one_nine_upper_has_finite_matched_exit",args=c.api.actual51_arguments;
 const at=c.source.indexOf(c.binders),end=c.source.indexOf(c.proof,at+c.binders.length);
 if(at<0||end<0)throw Error("parent source span");
 const parentResult=c.source.slice(at+c.binders.length,end).trim().slice(1).trim();
 const ls=c.audit.indexOf(c.literalBinders),le=c.audit.indexOf(":=",ls+c.literalBinders.length);
 if(ls<0||le<0)throw Error("parent literal span");
 const literalParent=c.audit.slice(ls+c.literalBinders.length,le).trim().slice(1).trim();
 const binders=c.binders.replace("same_u26_nine_one_nine_six_rows_ancestor_transition",endpoint);
 const literalBinders=c.literalBinders.replace("literal_same_u26_nine_one_nine_six_rows_ancestor_transition","literal_"+endpoint);
 let prefix=c.prefix.replace("import NormalSixteenSixRowsLowCarryPersistence\nimport ActualAncestorPhaseClosure","import NormalSixteenSixRowsAncestorTransition").replaceAll("namespace P196.Research.NormalSixteenSixRowsAncestorTransition","namespace P196.Research."+module);
 prefix+="open P196.Research.NormalSixteenSixRowsAncestorTransition\n\n";
 const common=["A","P","U","V","W","L","i","hA","hP","hU","hT","hR","hQ","hB","hWV","hLW","hi","hGrowA","hGrowP","hAP","hPU","hcU","hcT","hcR","hcQ","hcB","hcC","hsmall","state"];
 const generic=[
 {name:"same_upper_nine_successor",args:common},
 {name:"same_upper_nine_preserves_on_upper",args:[...common,"upperNext"]},
 {name:"same_upper_nine_has_finite_matched_exit",args:[...common.slice(0,17),"hHead",...common.slice(17)]}
 ].map(r=>{
  const at=core.indexOf("theorem "+r.name),end=core.indexOf(" := by",at);
  if(at<0||end<0)throw Error("generic header");
  const header=core.slice(at,end);
  return {...r,arity:r.args.length,source_header:header,literal_header:expandUpperRun(header).replace("theorem "+r.name,"theorem literal_"+r.name)};
 });
 const copied=c.copies.map(x=>x.text).join("\n\n")+"\n\n";
 const source=prefix+copied+core+binders+" :\n    ("+parentResult+") ∧\n    ("+appendix+") "+proof+"\n"+
 generic.map(g=>"#print axioms "+g.name).concat(["#print axioms "+endpoint]).join("\n")+"\nend P196.Research."+module+"\n";
 let auditPrefix=prefix.replace("import NormalSixteenSixRowsAncestorTransition","import "+module).replace("namespace P196.Research."+module,"namespace P196.Research."+module+"Audit");
 auditPrefix+="open P196.Research."+module+"\n\n";
 const literalAppendix=expandUpperRun(appendix);
 const audit=auditPrefix+generic.map(g=>g.literal_header+" :=\n  P196.Research."+module+"."+g.name+" "+g.args.join(" ")+"\n\n").join("")+
 literalBinders+" :\n    ("+literalParent+") ∧\n    ("+literalAppendix+") :=\n  P196.Research."+module+"."+endpoint+" "+args.join(" ")+"\n\n"+
 generic.map(g=>"#print axioms literal_"+g.name).concat(["#print axioms literal_"+endpoint]).join("\n")+"\nend P196.Research."+module+"Audit\n";
 return {module,endpoint,local:"/workspace/scratch/cap-normal-sixteen-upper-nine-ancestor-run-0001",
 source,audit,core,proof,prefix,copies:c.copies,generic,args,binders,literalBinders,parentResult,literalParent,appendix,literalAppendix,
 definitions:core.slice(0,core.indexOf("private theorem")),expanded_state:expandUpperRun("UpperNineState A P U V W L i"),expanded_future:expandUpperRun("FutureEntry (Q U L) L i"),
 source_parent_commit:"b93f2d7225631ca0563f8681a513237b06a039b0",source_parent_readback:"b51b0f81fb7f6ea1f3692ddcccc88acaa049d0de",
 status:"SOURCE_ONLY_PARENT_NATIVE_PENDING",native:0};
}
