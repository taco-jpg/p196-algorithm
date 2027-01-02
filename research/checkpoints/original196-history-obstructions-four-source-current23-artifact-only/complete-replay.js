function replayHistoryFourControl(bank, fixture) {
 const get=role=>{const sha=bank.role_index[role],r=bank.complete_texts[sha];if(!r)throw Error("missing role "+role);return r.utf8;};
 const H=eval("("+get("HASH_HELPER")+")")(), HB=eval("("+get("BYTE_HASH_HELPER")+")")();
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 for(const [sha,r]of Object.entries(bank.complete_texts))if(!same(H.ident(r.utf8),r.identity)||r.identity.git_blob!==sha)throw Error("text identity "+sha);
 const parse=role=>JSON.parse(get(role));
 const M=parse("PREPARED_MANIFEST"),C=parse("SOURCE_CATALOG"),P=parse("PROVIDERS"),B=parse("BUDGET");
 const BI={};for(const[k,r]of Object.entries(bank.recipes.build_input))BI[k]=r.from_role?get(r.from_role):r.literal;
 const built=eval("("+get("BUILDER")+")")(BI);
 if(built.code!==get("CONTROLLER"))throw Error("whole controller reconstruction");
 const source=eval("("+get("SOURCE_CHECKER")+")"),snapshots=parse("SOURCE_CHECK_SNAPSHOTS");
 const sourceResult=source(C,BI.targets,P,M,BI.driverSpecs,H.ident,snapshots);
 if(!same(sourceResult,parse("SOURCE_CHECKS")))throw Error("source report differs");
 const AI={fnParser:BI.fnParser,assignmentParser:BI.assignmentParser,builder:get("BUILDER"),buildInput:BI,controller:get("CONTROLLER"),base:BI.base,part02Helper:BI.part02Helper,catalog:C,providers:P,manifest:M,budget:B,baseManifest:parse("BASE_CURRENT20_MANIFEST")};
 const assembly=eval("("+get("ASSEMBLY_CHECKER")+")")(AI,H.ident);
 if(!same(assembly,parse("ASSEMBLY_CHECKS")))throw Error("assembly report differs");
 const V={};for(const[k,r]of Object.entries(bank.recipes.mod11_values)){const t=bank.complete_texts[r.git_blob].utf8;V[k]=r.parse?JSON.parse(t):t;}
 const owner=eval("("+get("OWNER_CHECKER")+")")(V,built.extraConstants.MOD11_COPY_POLICY,built.extraConstants,M,H.ident);
 if(!same(owner,parse("OWNER_CHECKS")))throw Error("owner report differs");
 const recipe=bank.recipes.part02_checker,I=JSON.parse(JSON.stringify(recipe.static));I.currentManifest=M;I.selectedCompiled=P.compiled_proof_providers;I.texts={};I.records={};I.historical={};I.physical=[];
 const decoded=t=>{try{return JSON.parse(t)}catch(_){return t}};
 for(const[k,role]of Object.entries(recipe.text_roles)){I.texts[k]=get(role);I.records[k]=decoded(I.texts[k]);}
 for(const[k,role]of Object.entries(recipe.historical_roles))I.historical[k]=parse(role);
 for(const roles of recipe.physical_text_roles){const row={texts:{}};for(const[k,role]of Object.entries(roles)){row.texts[k]=get(role);row[k]=parse(role);}I.physical.push(row);}
 const part02=eval("("+get("PART02_API_copy_checker")+")")(I,H.ident,HB.identBytes,[0]);
 if(part02.count!==136||!part02.all_passed)throw Error("Part02-only qualification");
 const rsrc=get("RENDERER"),renderer=eval("("+rsrc.slice(rsrc.indexOf("function "))+")");
 if(!same(H.ident(JSON.stringify(fixture)),bank.external_fixture.identity)||!fixture.synthetic_only)throw Error("complete inert Python fixture input identity");
 const f=JSON.parse(JSON.stringify(fixture.render_input));f.catalog=JSON.parse(fixture.catalog_utf8);f.providers=JSON.parse(fixture.provider_catalog_utf8);f.catalog_utf8=fixture.catalog_utf8;f.provider_catalog_utf8=fixture.provider_catalog_utf8;
 const output=renderer(f,H.ident);
 if(!same(output,parse("RENDERER_FIXTURE_OUTPUT"))||!same(output,fixture.render_output))throw Error("four-source renderer output differs");
 if(output.files.length!==4||output.files.some(r=>Object.keys(r.binding).length!==31)||Object.keys(output.admission).length!==7||output.admission.entries.length!==4)throw Error("exact four31/seven-field admission");
 const sourceNegativeRecords=[];
 const sourceInputs={catalog:C,specs:BI.targets,providers:P,manifest:M,drivers:BI.driverSpecs,snapshots};
 for(const[label,mutate]of eval("("+get("SOURCE_NEGATIVE_FACTORY")+")")()){const x=JSON.parse(JSON.stringify(sourceInputs));mutate(x);let error=null;try{source(x.catalog,x.specs,x.providers,x.manifest,x.drivers,H.ident,x.snapshots)}catch(e){error=e.message}if(!error)throw Error("accepted source mutant "+label);sourceNegativeRecords.push({label,rejected:true,error});}
 if(!same(sourceNegativeRecords,parse("SOURCE_NEGATIVES").records))throw Error("source negative report differs");
 const cache=new Map(),hc={ident:t=>{if(!cache.has(t))cache.set(t,H.ident(t));return cache.get(t);}};
 const rendererNegatives=eval("("+get("RENDERER_NEGATIVE_FACTORY")+")")(renderer,f,hc);
 if(!same(rendererNegatives,parse("RENDERER_NEGATIVES")))throw Error("renderer negative report differs");
 return {schema:"HISTORY_FOUR_CURRENT23_COMPLETE_REPLAY_V1",complete_texts:Object.keys(bank.complete_texts).length,source:sourceResult.count,assembly:assembly.count,actual_original_owner:owner.count,part02_only_original_and_physical:part02.count,source_negatives:sourceNegativeRecords.length,renderer_negatives:rendererNegatives.count,all_passed:true,python_executed:false,native_processes:0,repository_mutations:0};
}