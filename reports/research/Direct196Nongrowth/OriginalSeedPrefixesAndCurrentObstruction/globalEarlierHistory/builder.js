function build(I){
  const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
  const P=new Function(I.parser+";return{decl};")();
  const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
  const opens=I.opens.join("\n");
  const pre=I.imports.map(x=>"import "+x).join("\n")+"\n\n"+I.statusComment+"\nnamespace "+I.namespace+"\n\n"+opens+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
  const pieces=I.pieces;
  const source=pre+pieces.definitions+pieces.outerProof+pieces.scalarProof+"\n"+
    pieces.prefixHeader+" := "+pieces.prefixProof+"\n"+
    pieces.globalHeader+" := "+pieces.globalProof+
    "\n#print axioms three_nongrowing_eleven_two_prefix\n#print axioms global_not_nine_earlier_history\nend "+I.namespace+"\n";
  const decls=I.endpoints.map(e=>P.decl(source,"theorem "+e.name));
  for(let i=0;i<decls.length;i++)if(decls[i].names.join(",")!==I.endpoints[i].arguments.join(","))throw Error("ordered public binders "+i);
  let audit="import "+I.module+"\n\n"+opens+"\nopen "+I.namespace+"\n\nset_option autoImplicit false\n\n";
  for(const e of I.endpoints){
    audit+=e.header.replace("theorem "+e.name,"example")+" := by\n  exact "+I.namespace+"."+e.name+" "+e.arguments.join(" ")+"\n\n";
    audit+="#print axioms "+I.namespace+"."+e.name+"\n\n";
  }
  const metadata={schema:"k3-earlier-history-residual-metadata-v1",status:I.status,module:I.module,namespace:I.namespace,source:pin(source),audit:pin(audit),publics:decls.map((d,i)=>({name:I.endpoints[i].name,arguments:d.names,arity:d.names.length,domain:d.domain,result:d.result})),dependencies:I.dependencies.map(d=>({role:d.role,pin:d.artifact.pin,status:d.status})),qualifications:I.qualifications,execution:{sourceBuilds:1,authorComparisons:0,native:0,oldClassificationsReplayed:0,orbitEnumeration:0}};
  const ledger={schema:"k3-earlier-history-residual-ledger-v1",globalDomain:"CommonFrame t ell d and K3NotNine t ell W d e g only",selectedSeedPremise:false,globalCalls:I.globalCalls,physicalCalls:I.physicalCalls,clock:"Starting at t-6, iterPairs1/2/3 are actual t-5/t-4/t-3. Canonical equality is only used for width and in-range column sums.",outerCases:I.outerCases,prefixCases:I.prefixCases,retainedComplements:I.retainedComplements,fullPriorResult:"ExistingHeadRefinement is the complete unchanged old predecessor conclusion; all25 head alternatives remain.",firstHitUse:"hCommon supplies ht>=110 and the old complete caller. The new earlier-row construction uses numeric196_width_bounds(t-6); it does not supply a palindrome or selected seed.",proofs:{prefix:pieces.prefixProof,global:pieces.globalProof}};
  const reviewNotes={schema:"k3-earlier-history-residual-scope-v1",status:I.status,newConclusions:["six actual earlier outer-clock alternatives","global bounded canonical ancestry at t-6,t-5,t-4","three-NG/outer11 conditional residual set0,2,3,9,11,14","conditional G1=2 prefix1,7,15 or1,7,16 with exact reflected carries"],notEstablished:["SeedSelected t","the fourth earlier coefficient11","the fifth earlier coefficient in5..8","exclusion of the five other outer histories","any global196 contradiction","native acceptance of old R64 suppliers or this new source"],oldFailure:I.failureProvenance,prebuildCorrections:I.prebuildCorrections};
  return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",ledger:JSON.stringify(ledger,null,2)+"\n",scope:JSON.stringify(reviewNotes,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}
