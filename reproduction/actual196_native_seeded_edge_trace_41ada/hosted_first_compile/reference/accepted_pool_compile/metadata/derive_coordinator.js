function deriveCoordinator(I,F,H,N,createTools){
const t=createTools(I,F,H,N),{C,editor,pin}=t,e=editor('run_first_compile.py');e.names();
e.replace("PROTECTED_COUNT = int('201')","PROTECTED_COUNT = int('"+N.protectedPaths+"')",1);
for(const line of [...new Set(e.get().split('\n').filter(x=>x.includes(' == 90')||x.includes(' == 91')||x.includes("'accepted_dependencies': 90")))])e.replace(line,line.replaceAll(' == 90',' == 32').replaceAll(' == 91',' == 33').replaceAll("'accepted_dependencies': 90","'accepted_dependencies': 32"));
e.replace('Actual 90-pair inventory','Actual 32-pair inventory',1);
e.replace("review['endpoint_count'] == 3","review['endpoint_count'] == 4",1);
e.replace("len(parent_inventory['files']) == 31","len(parent_inventory['files']) == "+N.parentSourceFiles,1);
e.replace('All thirty-one reviewed SignedCapture source-preparation files and retained history','All fifty reviewed PoolTransport source-preparation files and retained history',1);
e.replace("plan['source_sha256'], 13047","plan['source_sha256'], "+C.source.bytes,2);
e.replace('same-object official replay and three fresh imported endpoint audits.','same-object official replay and four fresh imported endpoint audits.',1);
e.replace("plan['endpoint_count'] == 3","plan['endpoint_count'] == 4",1);
const donorEndpoints=JSON.parse(I.donor_plan).endpoints.map(x=>x.replaceAll('NativeSignedCaptureSemantics',C.name));
const asPy=xs=>"['"+xs.join("','")+"']";
e.replace(asPy(donorEndpoints),asPy(C.endpoints),1);
e.replace('p196_lookup_clause_capture_accepted_closure_guard','p196_lookup_pool_transport_accepted_closure_guard',1);
e.replace('PASS_EXACT_ACCEPTED_NUMERIC_AND_LOOKUP_FULL_IMPORT_BINDING','PASS_EXACT_ACCEPTED_LOOKUP_FULL_IMPORT_BINDING',1);
e.replace('p196-native-signed-capture-lookup-full-activation-gate-v1','p196-native-lookup-pool-transport-lookup-full-activation-gate-v1',1);
e.replace("PLAN_SHA = '"+H.identity(I.donor_plan).sha256+"'","PLAN_SHA = '"+pin('plan.json').sha256+"'",1);
e.finish();return {F:t.F,D:t.D};
}
return deriveCoordinator;
