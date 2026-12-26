
function buildFourSmallControls(baseline,facts,row) {
 const B=x=>typeof x==="string"?x:x.content,changes=[];
 function L(raw,prefix){const xs=raw.split("\n").filter(x=>x.startsWith(prefix));if(xs.length!==1)throw Error("Constant line "+prefix);return xs[0];}
 function R(path,raw,from,to,count=1){
  if(from===to||raw.split(from).length-1!==count)throw Error("Exact replacement "+path+" "+from.slice(0,95));
  changes.push({path,from,to,count});return raw.split(from).join(to);
 }
 let prepare=B(baseline.files["prepare_rows.py"]);
 const rp=(a,b,n=1)=>prepare=R(facts.preparer,prepare,a,b,n);
 rp("Copy exact accepted Foundation and stage two new reviewed sources, without proof execution.","Copy exact accepted Foundation and stage one new independently reviewed full3 source without proof execution.");
 rp(baseline.directory,facts.directory);rp(baseline.branch,facts.branch);
 rp(L(prepare,"MODULES="),"MODULES="+JSON.stringify([row.module]));
 rp(L(prepare,"AUTHORITIES="),"AUTHORITIES={"+JSON.stringify(row.module)+": ("+JSON.stringify(row.source_origin.packet_blob)+", "+JSON.stringify(row.source_origin.review_blob)+")}");
 rp(L(prepare,"AUDIT_PRINT_NAMES="),"AUDIT_PRINT_NAMES="+JSON.stringify([row.audit_print_names]));
 rp("p196-q5-nine-rows-payload-v1","p196-mirrored-four-small-payload-v1");
 rp("p196-r91-q5-nine-rows-input-v1","p196-r91-mirrored-four-small-input-v1");
 rp("source_name=short+('.r3.lean.txt' if index == 0 else '.lean.txt')","source_name=short+'.lean.txt'");
 const a=prepare.indexOf("            if index == 0:\n"),b=prepare.indexOf("            for key in ('module','endpoints'",a);
 if(a<0||b<0)throw Error("Review block boundaries absent");
 const old=prepare.slice(a,b);
 const current="            require(review['status']=='PASS_INDEPENDENT_SOURCE_API_FULL3_NATIVE_PENDING' and review['checks_passed']==206 and review['mathematical_findings']==22 and len(review['checks'])==206 and all(item['passed'] for item in review['checks']),'Exact independent full3 source review differs')\n"+
 "            require(review['source_corrections_requested']==[] and review['native_executions']==0 and review['old_native_executions']==0 and review['endpoints']==row['endpoints'] and review['complete_public_types']==row['type_examples'],'Complete independently reviewed full3 types required')\n";
 rp(old,current);
 rp("('module','endpoints','audit_print_names','audit_header','type_examples','audit_layout')","('module','endpoints','audit_header','type_examples','audit_layout')");
 rp("len(row['endpoints'])==len(row['type_examples'])==1 and row['audit_layout']=='batched','Each target requires full1 audit'","len(row['endpoints'])==len(row['type_examples'])==3 and row['audit_layout']=='batched','The new target requires the complete full3 audit'");
 rp("            printed=row['audit_print_names'][0]; endpoint=row['endpoints'][0]\n            require(printed==endpoint or (endpoint=='P196.Direct196Nongrowth.'+printed and '\\nopen P196.Direct196Nongrowth\\n' in row['audit_header']),'Exact namespace-resolved endpoint differs')",
 "            require(row['audit_print_names']==row['endpoints'],'Exact fully qualified full3 audit print names required')");
 rp("q5_nine_rows_gate.py",facts.driver);
 rp("p196-r91-q5-nine-rows-control-v1","p196-r91-mirrored-four-small-control-v1");
 rp("EXACT_TWO_TARGET_Q5_NINE_ROWS_PREPARED_NO_NATIVE","EXACT_ONE_TARGET_MIRRORED_FOUR_SMALL_FULL3_PREPARED_NO_NATIVE");
 let driver=B(baseline.files["q5_nine_rows_gate.py"]);
 const rd=(a,b,n=1)=>driver=R(facts.driver,driver,a,b,n);
 rd("Verify two new Q5 nine-row modules with exact accepted Foundation and no old proof execution.","Verify one new mirrored four-small full3 module with exact accepted Foundation and zero old native.");
 rd(L(driver,"MODULES = "),"MODULES = "+JSON.stringify([row.module]));
 rd("COUNTS = [1, 1]","COUNTS = [3]");
 rd(L(driver,"AUDIT_PRINT_NAMES = "),"AUDIT_PRINT_NAMES = "+JSON.stringify([row.audit_print_names]));
 rd(baseline.branch,facts.branch);
 rd(L(driver,"SOURCE_AUTHORITIES = "),"SOURCE_AUTHORITIES = "+JSON.stringify({[row.module]:{packet_blob:row.source_origin.packet_blob,review_blob:row.source_origin.review_blob}}));
 rd(L(driver,"GROUPS = "),'GROUPS = ["five_four_mirrored_four_small_following3"]');
 rd(L(driver,"SCOPES = "),'SCOPES = ["One new generic mirrored four-small full3 source; exact accepted Foundation copied with zero old native. Physical precursor and helper bodies are retained inside the reviewed source, without an additional module import."]');
 rd("q5_nine_rows_gate.py",facts.driver);
 rd("Exactly the two new Q5 nine-row modules required","Exactly the one new mirrored four-small module required");
 rd('["batched"] * 2','["batched"] * 1');
 rd("p196-r91-q5-nine-rows-control-v1","p196-r91-mirrored-four-small-control-v1");
 rd("Both immutable source authorities required","The exact immutable source authority is required");
 rd("Exact immutable source packet and independent full1 review required","Exact immutable source packet and independent full3 review required");
 rd('len(endpoints) == len(set(endpoints)) == 2, "Exactly two distinct endpoints required"','len(endpoints) == len(set(endpoints)) == 3, "Exactly three distinct endpoints required"');
 rd('and len(closure) == 3, "Exact two-new/one-old reachable closure differs"','and len(closure) == 2, "Exact one-new/one-old reachable closure differs"');
 rd('h.NATIVE_PROCESSES == 6, "Exactly six new native proof stages required"','h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required"');
 rd("TWO_MODULES_TWO_ENDPOINTS_PASS","ONE_MODULE_THREE_ENDPOINTS_PASS",2);
 rd("Two new source-reviewed Q5 nine-row modules in fixed order, two complete endpoint audits and six new proof stages. Only exact accepted Foundation is copied with zero old native. The physical target is blocked unless the scalar target passes; complete original partial outcomes remain preserved.",
 "One new independently source-reviewed mirrored four-small module, three complete endpoint audits and three new proof stages. Only exact accepted Foundation is copied with zero old native. Complete original partial outcomes remain preserved.");
 rd('"native_processes": 6','"native_processes": 3');
 let workflow=B(baseline.files["workflow.template.yml"]);
 const rw=(a,b,n=1)=>workflow=R("workflow.template.yml",workflow,a,b,n);
 rw("Serotine91 Q5 Nine Row Scalar R3 and Physical","Serotine91 Mirrored Four Small Following Full3");
 rw(baseline.branch,facts.branch);rw(baseline.directory,facts.directory,5);
 rw(".github/workflows/serotine91-q5-nine-rows-r3.yml",facts.workflow_path);
 rw("serotine91-q5-nine-rows-r3","serotine91-mirrored-four-small-following",2);
 rw("r91-q5-nine-rows-r3",facts.temp_prefix,25);
 rw("prepare_rows.py",facts.preparer);
 rw("q5_nine_rows_gate.py",facts.driver,2);
 rw("Copy only pinned Foundation Git blobs and prepare two new full1 targets","Copy pinned Foundation Git blobs and prepare one new full3 target");
 const nativeName=workflow.split("\n").filter(x=>x.includes("- name:")&&x.includes("Compile"));
 if(nativeName.length!==1)throw Error("Workflow native title");
 rw(nativeName[0],"      - name: Compile the new module replay its same object and audit all three full endpoints");
 let exporter=B(baseline.files["export_console_evidence.py"]);
 const re=(a,b,n=1)=>exporter=R("export_console_evidence.py",exporter,a,b,n);
 const match=exporter.match(/ALLOWLIST = \([\s\S]*?\n\)/);if(!match)throw Error("Exporter allowlist absent");
 const entries=[...match[0].matchAll(/\("([^"]+)", (\d+)\),/g)].map(x=>[x[1],Number(x[2])]);
 const allowlist=entries.filter(x=>!x[0].includes("ElevenFiveFourFiveNextPhysical")).map(([path,limit])=>[path.replaceAll("r91-q5-nine-rows-r3",facts.temp_prefix).replaceAll("ElevenFiveFourFiveNextScalar",row.module.split(".").pop()),limit]);
 if(allowlist.length!==31)throw Error("New exact31-member console allowlist differs");
 re(match[0],"ALLOWLIST = (\n"+allowlist.map(([p,n])=>"    ("+JSON.stringify(p)+", "+n+"),").join("\n")+"\n)");
 re("Read only the literal two-new-module evidence allowlist and emit bounded exact bytes.","Read only the literal one-new-module full3 evidence allowlist and emit bounded exact bytes.");
 re("P196_R91_Q5_NINE_ROWS_R3_BYTES_V1","P196_R91_MIRRORED_FOUR_SMALL_BYTES_V1");
 let outcome=B(baseline.files["save_job_outcomes.py"]);
 const oldSchema=outcome.match(/p196-[A-Za-z0-9-]+-original-job-outcomes-v1/);if(!oldSchema)throw Error("Outcome schema absent");
 outcome=R("save_job_outcomes.py",outcome,oldSchema[0],"p196-mirrored-four-small-original-job-outcomes-v1");
 return {prepare,driver,workflow_template:workflow,exporter,outcome,allowlist,changes};
}
