function checkCommonWindow(input,H) {
 const {source,driver,declarations,public_types,contracts,nodes,inherited,whole_suppliers,conditioned_peer,conditioned_source,conditioned_driver,conditioned_api,periodic_source,catalogue_source,provider_join,revision,initial,addition}=input;
 const checks=[],ck=(name,v)=>checks.push({name,pass:!!v});
 const own=nodes.find(x=>x.module==="P196.CarrySwitchOriginalCommonWindow");
 ck("exact own source",H.equal(H.textPin(source),own.source));
 ck("eight declarations",declarations.length===8);
 ck("eight complete imported types",public_types.length===8);
 ck("six theorems",declarations.filter(d=>d.kind==="theorem").length===6);
 ck("two definitions",declarations.filter(d=>d.kind==="def").length===2);
 ck("no private copied proof",declarations.every(d=>d.visibility!=="private"));
 ck("child driver namespace",driver.includes("namespace N152CarrySeparation.CarrySwitchOriginalCommonWindow.ImportedPublicTypes"));
 ck("driver noncomputable",driver.includes("noncomputable section"));
 ck("eight literal examples",(driver.match(/^example\\b/gm)||[]).length===8);
 ck("no proof admission",!(/\\b(?:sorry|admit|native_decide)\\b|^\\s*axiom\\s/m.test(source)));
 for(const d of declarations){
  ck(d.name+" source slice",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck(d.name+" header start",d.full_declaration.startsWith(d.full_header));
  ck(d.name+" header identity",H.equal(H.textPin(d.full_header),d.header_identity));
  ck(d.name+" full identity",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  ck(d.name+" source owner",H.equal(d.source,own.source));
 }
 for(const d of public_types){
  ck(d.name+" complete example",driver.includes(d.imported_example));
  ck(d.name+" example identity",H.equal(H.textPin(d.imported_example),d.imported_example_identity));
  ck(d.name+" explicit target",d.imported_example.includes(":=\n  "+d.qualified_name));
 }
 const sourceAudits=source.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>"N152CarrySeparation.CarrySwitchOriginalCommonWindow."+l.slice(14));
 const driverAudits=driver.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14));
 ck("six ordered source audits",sourceAudits.length===6);
 ck("literal source driver audit agreement",JSON.stringify(sourceAudits)===JSON.stringify(driverAudits));
 ck("thirty-nine complete contracts",contracts.length===39);
 for(const c of contracts){
  const owner=nodes.find(n=>n.module===c.module);
  ck(c.qualified_name+" exact owner",!!owner&&H.equal(c.source,owner.source));
  ck(c.qualified_name+" header hash",H.equal(H.textPin(c.full_header),c.header_identity));
  ck(c.qualified_name+" complete hash",H.equal(H.textPin(c.full_declaration),c.declaration_identity));
  const raw=whole_suppliers[c.module];
  if(raw!==undefined)ck(c.qualified_name+" whole source slice",raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  else {
   const old=inherited.find(x=>x.qualified_name===c.qualified_name&&H.equal(x.source,c.source));
   ck(c.qualified_name+" exact closed inherited row",!!old&&old.full_header===c.full_header&&old.full_declaration===c.full_declaration);
  }
 }
 ck("thirty-seven module cone",nodes.length===37);
 ck("thirty-three actual providers",nodes.filter(n=>n.object).length===33);
 const seen=new Set();let edges=0;
 for(const n of nodes){
  ck(n.module+" unique",!seen.has(n.module));
  for(const dep of n.imports){if(["Std","Lean"].includes(dep))continue;edges++;ck(n.module+" exact prior import "+dep,seen.has(dep));}
  ck(n.module+" whole source identity",H.equal(n.whole_source_reference,n.source));
  seen.add(n.module);
 }
 ck("forty-nine project edges",edges===49);
 ck("three pending parents plus own",nodes.filter(n=>!n.object).length===4);
 ck("fresh Catalogue identity",H.equal(nodes.find(n=>n.module==="P196.CarrySwitchMaximalCatalogue").source,catalogue_source));
 ck("literal periodic parent",H.equal(nodes.find(n=>n.module==="P196.CarrySwitchOriginalPeriodicFamily").source,periodic_source));
 ck("literal conditioned parent",H.equal(nodes.find(n=>n.module==="P196.CarrySwitchConditionedActual").source,conditioned_source));
 ck("closed conditioned peer source",H.equal(conditioned_peer.source,conditioned_source));
 ck("closed conditioned peer driver",H.equal(conditioned_peer.driver,conditioned_driver));
 ck("closed conditioned peer API",H.equal(conditioned_peer.api,conditioned_api));
 ck("twenty-three parent identity joins",provider_join.length===23);
 for(const r of provider_join){const n=nodes.find(n=>n.module===r.module);ck(r.module+" actual shared parent",!!n&&H.equal(n.source,r.source)&&H.equal(n.object,r.object));}
 let f=initial;
 for(const [i,op] of revision.operations.entries()){ck("local name delta "+i,f.slice(op.offset,op.offset+op.before.length)===op.before);f=f.slice(0,op.offset)+op.after+f.slice(op.offset+op.before.length);}
 ck("local name whole forward",f===source);
 let b=source;for(const op of revision.operations.slice().reverse()){b=b.slice(0,op.offset)+op.before+b.slice(op.offset+op.after.length);}
 ck("local name whole reverse",b===initial);
 for(const d of declarations)ck(d.name+" original full header retained",initial.includes(d.full_header));
 for(const e of addition.entries){ck(e.module+" empty before",e.before==="");ck(e.module+" exact addition identity",H.equal(H.textPin(e.after),e.after_identity));}
 const markers=[
 "∀ j, j ≤ t →",
 "Realizes q L threshold (iterate F j c) K (n+j)",
 "conditioned_profile_joint_predecessor q L B threshold ha hLow",
 "R hDown target.1.1 target.1.2 target.2 hTarget",
 "conditioned_joint_forget q L threshold R pattern center",
 "Nat.le_trans (hGreatest.2 b hb) (hRank source target hEdge)",
 "CommonWindow q L threshold F (F (points i)) t",
 "hRestricted k i",
 "(congrArg F hk).trans (hPhysical source (F (points i)) hEdge)",
 "hFuture j hjt",
 "(iterate_add F 1 j (points i)).symm",
 "have hTime : (n+1)+j=n+(j+1)",
 "c hc t (max T H)",
 "(original_row_bounds q L ha (n+j)).1",
 "have hTime : n+(j+1)=(n+j)+1",
 "hRestricted,hEdges,hPeriods,?_"
 ];
 for(const m of markers)ck("exact window composition "+m,source.includes(m));
 ck("same physical identification premise",source.includes("(hPhysical : ∀ a b, ActualEdge q L threshold a b → F a = b)"));
 ck("same rank premise",source.includes("(hRank : ∀ a b, ActualEdge q L threshold a b → rank b ≤ rank a)"));
 ck("same low-switch premise",source.includes("(transitionSupport (halfWidth q L t) (low q L t)).length ≤ B"));
 ck("true center retained",contracts.some(c=>c.name==="ActualControl"&&c.full_declaration.includes("centerWord (rows q L n) (fullWidth q L n)=center")));
 return {schema:"P196_ORIGINAL_COMMON_WINDOW_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,execution:{source:0,driver:0,provider:0,native:0,original_endpoint:0,ref:0}};
}