function validateAuthority(F,H) {
 const J=p=>JSON.parse(F[p]),checks=[];
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name)};
 const core=J("authority/core671.json"),a=J("authority/Root144_original641_acceptance.json"),cur=J("authority/current671.json");
 ck("exact core671 source",H.id(F["authority/core671.json"]).sha256==="75ba73e9e153f2c86188a939b0164176ab3f7bf11fea79c248dacfa1e22354de");
 ck("exact Root144 intake",H.id(F["authority/Root144_original641_acceptance.json"]).sha256==="d546a72efd726c133054fb4d485b3a314aef45a7a8e729c5b3cec0d7a94457aa");
 ck("671 actual entries",core.accepted_count===671&&core.pairs.length===671&&a.new_accepted_count===671);
 ck("original641 four successes only",a.accepted.length===4&&a.failed_position===5&&a.unattempted===21&&a.full_batch_success===false);
 ck("Root144 full checks",a.checks.length===144&&a.checks.every(x=>x.pass));
 ck("original console closed",a.original_console_status==="PERMANENTLY_CLOSED"&&a.original_console_acquisitions===1&&a.root_payload_acquisitions===0);
 for(const r of a.accepted){const p=core.pairs.find(x=>x.module===r.module);ck("current exact accepted tuple "+r.ordinal,!!p&&p.source_sha256===r.source_sha256&&p.object_sha256===r.object_sha256&&JSON.stringify(p.imports)===JSON.stringify(r.imports));}
 for(const r of cur.five_changed_body_suppliers){const p=core.pairs.find(x=>x.module===r.module);ck("complete accepted supplier "+r.module,!!p&&H.id(F[r.path]).sha256===p.source_sha256&&JSON.stringify(p)===JSON.stringify(r.accepted_tuple));}
 ck("fd37 accepted current authority",cur.five_changed_body_suppliers.find(x=>x.module.endsWith("RootEightPhaseFortyThreeTwoFiftyFive")).accepted_tuple.source_sha256==="fd37d51ef3ae57db149dc1ea998baffa3a66a1002444ec8360e817bb5e6be8fd");
 ck("direct LateHeads accepted669",cur.unchanged_direct_project_import.ordinal===669&&cur.unchanged_direct_project_import.source_sha256==="8dab464eafda302c5ecacb86b04964da5ad1e74d0fff5ab633f4659e6a5c5ddb");
 ck("source-only repair not admitted",cur.source_only&&!cur.current_repair.accepted&&!core.pairs.some(x=>x.source_sha256===cur.current_repair.sha256));
 ck("unchanged current source",H.id(F["RootEightPhaseFortyThreeSevenSixZeroLateRepeated.lean"]).sha256==="6c42f54b7408ef147527ef0f435ec484165f7c9fce52afbdf0afd5cc95b356bb");
 return {schema:"p196-late-repeated-repair-authority-validation/v1",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,all_pass:checks.every(x=>x.pass),original_access:false,native_execution:false};
}
