function reviewFoundationCollector(B,H,G){
const checks=[],eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b))}),ck=(id,v)=>checks.push({id,pass:!!v});
const f=r=>{const x=B.files.find(x=>x.role===r);if(!x)throw Error(r);return x;},s=r=>f(r).text,j=r=>JSON.parse(s(r));
const P=s("current_publisher"),O=s("baseline_publisher"),W=s("current_workflow"),OW=s("baseline_workflow"),A=j("api"),I=j("inverse"),C=j("config_artifact"),K=j("contract"),Q=j("scope");
for(const x of B.payloads){eq("custody."+x.role,G.textPin(x.text),x.pin);}
eq("custody.count",B.payloads.length,34);eq("custody.total_bytes",B.payloads.reduce((n,x)=>n+x.pin.bytes,0),1786875);
eq("baseline.executed_large_publisher",G.textPin(O).git_blob,"6084ce8019bda5e6dd60f20d6e9d63b88a1536be");eq("baseline.executed_large_workflow",G.textPin(OW).git_blob,"d014f33aa9aa85ede6fa537c17a37d643c1cc97e");
eq("current.publisher",G.textPin(P).git_blob,"f0bf4614ef13f2a0fbee758305e787f5b2027b11");eq("current.workflow",G.textPin(W).git_blob,"2bdae3f65e7202490f0a9e3bd1c9bc14e0c8949c");
for(const [kind,old,current,groups] of [["publisher",O,P,B.publisher_delta],["workflow",OW,W,B.workflow_delta]]){
let t=old;eq(kind+".group_count",groups.length,kind==="publisher"?14:6);
for(let i=0;i<groups.length;i++){const d=groups[i];eq(kind+".delta."+i+".count",t.split(d.from).length-1,d.count);t=t.split(d.from).join(d.to);}
eq(kind+".exact_complete_derivation",t,current);
eq(kind+".recorded_groups",I[kind].groups.map(x=>({from:x.from,to:x.to,count:x.count})),groups);
}
const decl=[...P.matchAll(/^(class|def) (\w+)[^\n]*:/gm)];
eq("API.complete_decl_count",decl.length,10);eq("API.complete_names",decl.map(x=>x[2]),A.top_level_declarations.map(x=>x.name));
for(let i=0;i<decl.length;i++){const d=decl[i],a=A.top_level_declarations[i],end=i+1<decl.length?decl[i+1].index:P.length;eq("API."+d[2]+".start",a.start_utf16,d.index);eq("API."+d[2]+".end",a.end_utf16,end);eq("API."+d[2]+".header",a.header,d[0]);eq("API."+d[2]+".header_end",a.header_end_utf16,d.index+d[0].length);eq("API."+d[2]+".full_region",a.text,P.slice(d.index,end));if(i<8)eq("generic."+d[2],a.text,O.slice(a.baseline.start_utf16,a.baseline.end_utf16));}
eq("API.main_includes_separately_bound_entrypoint",A.top_level_declarations.at(-1).end_utf16,P.length);
eq("entrypoint.source_tail",P.slice(A.entrypoint.current_start_utf16),'if __name__ == "__main__":\n    main()\n');eq("entrypoint.unchanged",P.slice(A.entrypoint.current_start_utf16),O.slice(A.entrypoint.baseline_start_utf16));
for(const n of A.preserved_nested_declarations){eq("nested."+n.name+".whole",n.current.text,n.baseline.text);eq("nested."+n.name+".source",P.slice(n.current.start_utf16,n.current.end_utf16),n.current.text);eq("nested."+n.name+".baseline",O.slice(n.baseline.offset_utf16,n.baseline.end_utf16),n.baseline.text);}
eq("order.fixed",C.download_order,[18012261453,18011861910]);ck("order.numeric_sort_would_be_wrong",18011861910<18012261453);ck("order.explicit_receipt_first",P.includes("for aid in (18012261453, 18011861910):"));ck("order.no_sorted_expected",!P.includes("for aid in sorted(EXPECTED):"));
for(const a of C.originals){const q=B.fresh_artifacts.find(x=>x.id===a.id);ck("fresh."+a.id+".present",q);if(q){eq("fresh."+a.id+".bytes",q.size_in_bytes,a.bytes);eq("fresh."+a.id+".sha",q.digest,"sha256:"+a.sha256);eq("fresh."+a.id+".run",q.workflow_run.id,52195700673);eq("fresh."+a.id+".head",q.workflow_run.head_sha,"aade2e997597febfd4011619c3a33f4637f6d459");eq("fresh."+a.id+".expiry",q.expired,false);}}
const selected=["PACKED_MEMBER, PACK_RECEIPT_MEMBER",'"prefix_intake/source_pins.json", "prefix_intake/intake_receipt.json"','"prefix_intake/modules.json", "evidence/ACTUAL_INTAKE_BINDINGS.json"','"evidence/SUCCESSOR_TRANSPORT_BINDINGS.json"'];
for(let i=0;i<selected.length;i++)ck("selected.binding."+i,P.includes(selected[i]));
for(const x of ["MAX_MEMBER = 64 * 1024**2","MAX_EXPANDED = 512 * 1024**2","PART = 4 * 1024**2",'assert MAX_MEMBER < info.file_size <= MAX_EXPANDED','assert offset == info.file_size and digest.hexdigest() == binding["sha256"]','"original_member_git_blob_created": False','"inner_archive_expanded": False','"recompression": False','assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"'])ck("preserved.guard."+x,P.includes(x)&&O.includes(x));
ck("raw.archive.preserved_before_inspection",P.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<P.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
ck("directory.preserved_before_size_guards",P.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<P.indexOf("assert 0 < len(infos) <= 10000"));
eq("resources.unchanged_block",P.slice(P.indexOf("    os.sched_setaffinity("),P.indexOf("    started = time.monotonic()")),O.slice(O.indexOf("    os.sched_setaffinity("),O.indexOf("    started = time.monotonic()")));
ck("no.source_helper.execution",!/(?:subprocess|os\.system|\beval\(|\bexec\()/.test(P));
eq("scope.only_expected_pairs",Q.expected_pairs,624);eq("scope.excluded",Q.excluded_targets,["P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions","P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"]);
eq("scope.not_admitted",Q.actual_successor,{map:null,receipt:null,plan:null,packed_transport:null,admission:null});
eq("ownlog.consumed",Q.producer.ownlog.status,"CONSUMED_FOREVER");eq("ownlog.forbidden_retry",Q.producer.ownlog.request_permitted,false);
eq("first_branch.absent",B.branch_preflight?.error_data?.status,"404");
return {schema:"p196.e8.foundation-first-collector-root-independent-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),original_requests:0,opaque_body_reads:0,local_source_remote_gets:0,compiler_calls:0,replay_calls:0};
}
