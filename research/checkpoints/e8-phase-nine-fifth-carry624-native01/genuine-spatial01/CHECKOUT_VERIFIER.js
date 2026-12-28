function verifyFifthCheckout(packet,F,evidence,treeHash){
 const checks=[],C=(name,pass,detail={})=>checks.push({name,pass:Boolean(pass),...detail});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const tidy=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,size:e.size});
 const wf=F.current_workflow.text,match=wf.match(/sparse-checkout: \|\n((?:[ ]{12}\/[^\n]+\n)+)/);
 if(!match)throw Error("Exact sparse block absent");
 const sparse=match[1].trim().split("\n").map(s=>s.trim().replace(/^\//,""));
 const runtime=F.runtime_consumers.value.entries,paths=runtime.map(r=>r.path);
 C("sparse:98_exact_paths",sparse.length===98&&eq(sparse,paths));C("sparse:no_duplicate_paths",new Set(paths).size===98);
 C("counts:89_8_1",runtime.filter(r=>r.kind==="FRESH_CANONICAL_FIXED_ROOT149_LEAF").length===89&&runtime.filter(r=>r.kind==="EXACT_NEW_ORDINARY_CONTROL_ALIAS").length===8&&runtime.filter(r=>r.kind==="EXACT_EXISTING_OPAQUE_SOURCE_ALIAS").length===1);
 for(const n of evidence.nodes){C("canonical:"+n.sha,n.truncated===false&&treeHash(n.tree)===n.sha);C("unique_entries:"+n.sha,new Set(n.tree.map(e=>e.path)).size===n.tree.length);}
 for(const row of evidence.current){const r=row.expected,e=row.current.entry;
 C("leaf_pin:"+r.path,e.sha===r.pin.git_blob&&e.size===r.pin.bytes&&e.type==="blob"&&e.mode==="100644");
 C("declared_entry:"+r.path,eq(tidy(e),tidy(r.entry)));
 C("path_chain:"+r.path,row.current.chain.map(z=>z.component).join("/")===r.path);
 if(row.parent){C("parent_exact:"+r.path,eq(tidy(e),tidy(row.parent.entry)));C("executed_baseline_exact:"+r.path,eq(tidy(e),tidy(row.baseline.entry)));}
 }
 for(const row of evidence.baseline_controls){C("executed_control:"+row.role,row.actual.entry.sha===row.expected.git_blob&&row.actual.entry.size===row.expected.bytes);}
 const parts=F.input_parts.value,partRows=runtime.filter(r=>/\/part-\d+\.bin$/.test(r.path)&&r.path.includes("EightCarry08AfterTail623Intake01"));
 C("parts:68_exact_count",parts.parts.length===68&&partRows.length===68);
 let offset=0;for(let i=0;i<parts.parts.length;i++){const p=parts.parts[i],r=partRows.find(r=>r.path===p.path);C("part:"+i,!!r&&r.pin.git_blob===p.git_blob_sha&&r.pin.bytes===p.bytes&&p.offset===offset&&/^[0-9a-f]{64}$/.test(p.sha256));offset+=p.bytes;}
 C("parts:complete_length",offset===281242406);C("parts:whole_never_fetched",F.runtime_consumers.value.original_packed_whole_created===false&&F.runtime_consumers.value.uncreated_whole_fetch_permitted===false);
 C("opaque:no_body_get",evidence.opaque_body_reads===0&&evidence.original_archive_requests===0&&evidence.local_source_gets===0);
 const failed=checks.filter(c=>!c.pass);return{schema:"e8-fifth-native01-genuine-checkout-checks-v1",checks,check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed};
}
