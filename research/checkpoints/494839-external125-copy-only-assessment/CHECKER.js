function checkCopyOnly125(C,H){
const rows=[];const check=(name,value,details)=>{rows.push({name,pass:!!value,...(details===undefined?{}:{details})});};const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const name of ["adapter","donor","alternate","fixture","regression","helper","workflow"]){const x=C[name];check(name+" exact full source",eq(H.textPin(x.raw),x.pin));}
const M=C.map.data, X=C.materialization.data, I=C.intake.data, R=C.runtime.data, T=C.transport.data, A=C.adapter.raw;
check("118-file reviewed map",M.files.length===118&&M.count===118);
check("61 text-only materialization entries",X.files.length===61&&X.provider_payloads_in_this_text_manifest===0);
check("same exact destination root",X.destination_root==="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2");
check("52 external intake metadata entries",I.files.length===52&&I.root==="/workspace/scratch/5c8c105226cc/f894_consumers_intake");
check("125 preparation no native actions declared",M.source_entries===0&&M.native_actions===0&&M.provider_executions===0);
check("16 helper fixtures",(C.fixture.raw.match(/def test_/g)||[]).length===16);
check("17 caller regressions",(C.regression.raw.match(/def test_/g)||[]).length===17);
check("fixture no native subprocess call",!/(?:Popen|subprocess\.run|os\.system)\s*\(/.test(C.fixture.raw));
check("regression no native subprocess call",!/(?:Popen|subprocess\.run|os\.system)\s*\(/.test(C.regression.raw));
check("1476 required runtime records",R.records.length===1476&&R.expected_standard_inputs===1471&&R.runtime_identity_inputs===5);
check("21 required checker source records",R.official_checker_source_records.length===21);
check("exact original checker source revision",R.official_checker_revision==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
const checker=R.records.filter(r=>r.actual.path.endsWith("/.lake/build/bin/lean4checker"));
check("exactly one binary readiness row",checker.length===1);
const b=checker[0];check("fixed checker binary size",b.actual.bytes===154840392);check("fixed checker binary sha256",b.actual.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
check("fixed checker binary logical identity",b.actual.git_blob==="a7fa18115acdb60eb49cd24ca18c66b7f6222b4d");
check("binary destination exact",b.actual.path==="/workspace/scratch/5c8c105226cc/fresh_restore/runtime/checker_git/.lake/build/bin/lean4checker");
check("binary permissions exact",b.actual.permissions===493);check("historical binary row passed",b.pass===true);
check("runtime function hashes actual files",A.includes('for r in R["records"]+R["official_checker_source_records"]:')&&A.includes('observed.append({"path":p["path"],**exact(p["path"],p)})'));
check("runtime gate precedes provider copy",A.includes('tests=pure_tests(D,P,W);rt=runtime(C);copies=pairs(D,providers)'));
check("runtime record has no selected carrier field",!Object.keys(b).some(k=>/carrier|transport|url|archive/.test(k)));
check("text map contains no binary carrier",!JSON.stringify(M).includes(b.actual.git_blob));
check("provider transport contains no binary carrier",!JSON.stringify(T).includes(b.actual.git_blob));
check("copy-only alternate contains no checker route",!C.alternate.raw.includes("lean4checker"));
check("donor execute explicitly builds checker",C.donor.raw.includes('[str(toolchain / "bin/lake"), "build", "Lean4Checker", "lean4checker"]'));
check("124 original provider rows",T.provider_count===124&&T.rows.length===124);
check("124 unique modules",new Set(T.rows.map(r=>r.module)).size===124);
check("124 source byte total",T.rows.reduce((n,r)=>n+r.raw_source.bytes,0)===1481532);
check("124 object byte total",T.rows.reduce((n,r)=>n+r.raw_object.bytes,0)===97609120);
for(const r of T.rows){check("literal original pair "+r.module,["bytes","sha256","git_blob"].every(k=>r.raw_source[k]===r.selected_record.source[k]&&r.raw_object[k]===r.selected_record.object[k]));}
check("84/38/2 exact category counts",T.categories.original334_actions===84&&T.categories.historical_physical_carriers===38&&T.categories.individual_accepted_archives===2);
const p=T.archives.original334_actions;check("original334 exact archive identity",p.artifact_id===17973092001&&p.bytes===472674181&&p.sha256==="37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc");
check("source-only receipt scope",R.lean_invocations===0&&R.checker_invocations===0&&R.provider_builds===0&&R.provider_replays===0);
return {schema:"P196_ROOT494839_EXTERNAL125_COPY_ONLY_STATIC_CHECKS_V1",comparisons:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),rows,execution:{python:false,lean:false,provider:false,archive_download:false,workflow:false},qualification:"These are static input and contract comparisons. They do not establish current binary availability or execute the16 fixtures,17 regressions, or prepare()."};
}
