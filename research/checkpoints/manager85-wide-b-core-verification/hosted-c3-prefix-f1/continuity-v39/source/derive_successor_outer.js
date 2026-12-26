function deriveNg9SuccessorOuter(input,H,canon) {
 const need=(v,m)=>{if(!v)throw Error(m);},clone=x=>JSON.parse(JSON.stringify(x));
 const pin=b=>({bytes:H.utf8(b).length,sha256:H.sha256(b),git_blob:H.gitBlob(b)}),eq=(a,b)=>canon(a)===canon(b);
 const before=Object.fromEntries(input.baseline.files.filter(f=>f.path.startsWith("candidate/")).map(f=>[f.path.slice(10),f.content]));
 const files={...before},edits=[];
 const replace=(path,a,b,count=1)=>{need(a!==b,"Distinct edit "+path);const found=files[path].split(a).length-1;need(found===count,"Exact edit count "+path+" "+a.slice(0,90)+" got "+found);files[path]=files[path].split(a).join(b);edits.push({path,old:a,new:b,count});};
 const span=(body,name)=>{const starts=[...body.matchAll(/^function ([A-Za-z0-9_]+)\(/gm)],i=starts.findIndex(m=>m[1]===name);need(i>=0,"Function "+name);return body.slice(starts[i].index,i+1<starts.length?starts[i+1].index:body.length);};
 const changeFunction=(name,fn)=>{const path="readiness_validator.js",a=span(files[path],name),b=fn(a);replace(path,a,b);};
 need(pin(before["readiness_validator.js"]).sha256==="b5c2eaba6f3cb12344288cace730dfae93ae526acd14f3d2cf75053321222619","Exact reviewed historical R1");
 const oldK=Function(before["readiness_validator.js"]+";return prefix83FixedConstants();")(),K=clone(oldK);
 const c=JSON.parse(input.manifest_body),core=JSON.parse(input.core_delta_body),review=JSON.parse(input.review_body),event=JSON.parse(input.handoff_body),allocation=JSON.parse(input.allocation_body),claims=JSON.parse(input.claim_body);
 need(input.manifest_body===canon(c)&&c.activation_enabled===false,"Exact canonical inactive successor");
 need(core.native_calls===0&&core.activation_enabled===false&&core.schema==="manager231-ng9-remaining3-source-transport-delta-v1","Same inactive delta protocol");
 const a=c.execution_authority,s=c.current_execution_successor,h=c.historical_8537_authority;
 need(a.native_owner_agent_number===257&&a.executor_agent_number===257&&a.native_fence===2&&a.native_allocation_event===8753&&a.native_task_id==="p196-c3-nongrowing-bit-classification-native-9-24-r231","Genuine current successor authority");
 need(event.seq===8753&&event.replyTo===8750&&event.actor==="agent:82"&&event.sender.number===82&&event.target==="agent:257"&&pin(input.handoff_body).sha256==="b0cb2545aa33be5b32b80a87978dbd14613d200a12a7f5218e52407f4fce865b","Exact original8753 source handoff");
 need(pin(input.allocation_body).sha256==="89bc487a14be96f1b8def3e946220455b9af4877a6d50fa37bd2590bd5cc3fa8"&&pin(input.claim_body).sha256==="26fd09656a6d8d7aff4773c47faa69ee9c915799c871a612d174b9b55d3ed03b","Exact original source and task records");
 need(eq(c.source_allocation,s)&&s.event===8753&&s.prior_allocation_event===8537&&s.native_execution_authorized===false&&eq(c.native_allocation_receipt,s.allocation_record)&&eq(c.native_allocation_event_record,s.event_record)&&eq(c.current_native_claim_record,s.initial_executor_claim_record),"Distinct current successor aliases");
 need(eq(h.source_allocation,oldK.SOURCE_ALLOCATION)&&h.execution_authority.executor_agent_number===231&&h.execution_authority.native_fence===1&&h.execution_authority.native_allocation_event===8537,"Exact historical8537 projection");
 need(c.native_scope_sha256===oldK.NATIVE_SCOPE_SHA&&pin(canon(c.accepted_imports)).sha256===oldK.ACCEPTED89_ROWS_SHA&&pin(canon(c.targets)).sha256===oldK.TARGETS_SHA&&pin(canon(c.resource_limits)).sha256===oldK.RESOURCE_LIMITS_SHA,"Unchanged mathematical scope and limits");
 need(review.schema==="manager231-ng9-remaining3-core-source-review-v1"&&review.failed_checks===0&&review.blockers.length===0&&review.native_calls===0&&review.executable_guard_checks_completed===false&&review.controller_sha256===pin(input.controller_body).sha256&&review.authority_sha256===pin(input.authority_body).sha256&&review.inactive_manifest_sha256===pin(input.manifest_body).sha256&&review.manifest_sha256===pin(input.manifest_body).sha256,"Actual independent successor core source review");
 need(c.files.find(f=>f.path==="gate.py").sha256===pin(input.controller_body).sha256&&c.files.find(f=>f.path==="native_authority_adapter.py").sha256===pin(input.authority_body).sha256,"Actual controller and authority closed members");
 Object.assign(K,{NATIVE_ALLOCATION_EVENT:8753,ALLOCATION_RECEIPT_BYTES:s.allocation_record.bytes,ALLOCATION_RECEIPT_PATH:s.allocation_record.path,ALLOCATION_RECEIPT_SHA:s.allocation_record.sha256,AUTHORITY_SHA:pin(input.authority_body).sha256,CONTROLLER_SHA:pin(input.controller_body).sha256,CORE_PAYLOAD_SHA:pin(input.core_delta_body).sha256,INPUT_CONTRACT_SHA:c.files.find(f=>f.path==="evidence/input-contract.json").sha256,INACTIVE_MANIFEST_SHA:pin(input.manifest_body).sha256,INACTIVE_MANIFEST_BYTES:pin(input.manifest_body).bytes,ACTIVE_MANIFEST_SHA:pin(canon({...c,activation_enabled:true})).sha256,ACTIVE_MANIFEST_BYTES:pin(canon({...c,activation_enabled:true})).bytes,PACKET_MEMBER_COUNT:c.files.length+1,SELECTED_SOURCE_COUNT:c.files.length+3,SELECTED_PACKET_PATHS:c.files.map(f=>f.path),SOURCE_REVIEW_SHA:pin(input.review_body).sha256,SOURCE_REVIEW_BYTES:pin(input.review_body).bytes,SOURCE_REVIEW_SCHEMA:review.schema,SOURCE_REVIEW_STATUS:review.status,CURRENT_SOURCE_ALLOCATION:clone(s),HISTORICAL8537_AUTHORITY:clone(h),CURRENT_SUCCESSOR_EVENT:clone(event),CURRENT_SUCCESSOR_ALLOCATION_CANONICAL_SHA:pin(canon(allocation)).sha256,CURRENT_SUCCESSOR_INITIAL_CLAIM:clone(claims.claims.ng9.structuredContent.task),SERIALIZED_HANDOFF_BASIS:"Original failed NG9 cleanup8476 and scoped checked8492, original queue8401, and fresh current257 coordination"});
 const common="prefix83_transport_common.py";
 for(const [x,y] of [
 ['row["agentNumber"] == 231','row["agentNumber"] == 257'],
 ['event["actor"] == "agent:231"','event["actor"] == "agent:257"'],
 ['event["sender"]["number"] == 231','event["sender"]["number"] == 257'],
 ['identity["native_owner_agent_number"] == identity["executor_agent_number"] == 231','identity["native_owner_agent_number"] == identity["executor_agent_number"] == 257'],
 ['identity["native_fence"] == 1','identity["native_fence"] == 2'],
 ['SOURCE_ALLOCATION_EVENT = 8537','SOURCE_ALLOCATION_EVENT = 8753'],
 ["GATE_SHA = '"+oldK.CONTROLLER_SHA+"'","GATE_SHA = '"+K.CONTROLLER_SHA+"'"],
 ["AUTHORITY_SHA = '"+oldK.AUTHORITY_SHA+"'","AUTHORITY_SHA = '"+K.AUTHORITY_SHA+"'"],
 ["CORE_MANIFEST_SHA = '"+oldK.INACTIVE_MANIFEST_SHA+"'","CORE_MANIFEST_SHA = '"+K.INACTIVE_MANIFEST_SHA+"'"],
 ["CORE_MANIFEST_BYTES = "+oldK.INACTIVE_MANIFEST_BYTES,"CORE_MANIFEST_BYTES = "+K.INACTIVE_MANIFEST_BYTES],
 ["CORE_PAYLOAD_SHA = '"+oldK.CORE_PAYLOAD_SHA+"'","CORE_PAYLOAD_SHA = '"+K.CORE_PAYLOAD_SHA+"'"],
 ["SOURCE_REVIEW_STATUS = '"+oldK.SOURCE_REVIEW_STATUS+"'","SOURCE_REVIEW_STATUS = '"+K.SOURCE_REVIEW_STATUS+"'"]
 ])replace(common,x,y);
 const commonSHA=pin(files[common]).sha256,oldCommonSHA=pin(before[common]).sha256;
 for(const p of ["prefix83_materializer.py","prefix83_guard_checks.py","prefix83_preflight.py","prefix83_grant_bridge.py","prefix83_native_outer.py","prefix83_terminal_export.py"])replace(p,"COMMON_SHA = '"+oldCommonSHA+"'","COMMON_SHA = '"+commonSHA+"'");
 replace("prefix83_guard_checks.py","c['execution_authority']['native_fence']==1 and c['execution_authority']['executor_agent_number']==231","c['execution_authority']['native_fence']==2 and c['execution_authority']['executor_agent_number']==257");
 replace("prefix83_grant_bridge.py",'"native_owner_agent_number":231,"executor_agent_number":231','"native_owner_agent_number":257,"executor_agent_number":257');
 replace("prefix83_grant_bridge.py","READY_WAITING_FOR_ROOT231_GRANT","READY_WAITING_FOR_ROOT257_GRANT",2);
 replace("prefix83_grant_bridge.py","fresh current231 coordination","fresh current257 coordination");
 replace("prefix83_grant_bridge.py","Genuine later root231 NG9 grant event missing","Genuine later root257 NG9 grant event missing");
 Object.assign(K,{MATERIALIZER_SHA:pin(files["prefix83_materializer.py"]).sha256,GUARD_SHA:pin(files["prefix83_guard_checks.py"]).sha256,PREFLIGHT_SHA:pin(files["prefix83_preflight.py"]).sha256,BRIDGE_SHA:pin(files["prefix83_grant_bridge.py"]).sha256});
 const config=JSON.parse(before["prefix83_config.template.json"]);
 Object.assign(config,{authority_sha256:K.AUTHORITY_SHA,core_manifest_sha256:K.INACTIVE_MANIFEST_SHA,core_payload_sha256:K.CORE_PAYLOAD_SHA,gate_sha256:K.CONTROLLER_SHA});
 Object.assign(config.future,{active_manifest_bytes:K.ACTIVE_MANIFEST_BYTES,active_manifest_sha256:K.ACTIVE_MANIFEST_SHA,allocation_record:{bytes:K.ALLOCATION_RECEIPT_BYTES,sha256:K.ALLOCATION_RECEIPT_SHA},execution_authority:Object.fromEntries(Object.keys(config.future.execution_authority).map(k=>[k,a[k]])),independent_source_review:{bytes:K.SOURCE_REVIEW_BYTES,sha256:K.SOURCE_REVIEW_SHA},preflight_guard_program_sha256:K.GUARD_SHA,reviewed_inactive_manifest_sha256:K.INACTIVE_MANIFEST_SHA});
 replace("prefix83_config.template.json",before["prefix83_config.template.json"],canon(config));K.CONFIG_TEMPLATE_SHA=pin(files["prefix83_config.template.json"]).sha256;
 const table=oldK.SOURCES.map(row=>{const content=row.path==="core_delta.json"?input.core_delta_body:row.path==="independent_source_review.json"?input.review_body:files[row.path];return content===undefined?clone(row):{...row,...pin(content)};});
 need(table.length===24&&new Set(table.map(x=>x.path)).size===24,"Unchanged acquisition table cardinality");
 const q=s=>"'"+s.replaceAll("\\","\\\\").replaceAll("'","\\'")+"'",repr=rows=>"["+rows.map(r=>"{'path': "+q(r.path)+", 'bytes': "+r.bytes+", 'sha256': "+q(r.sha256)+", 'git_blob': "+q(r.git_blob)+"}").join(", ")+"]";
 for(const p of ["acquire_remaining3_sources.py","workflow.enabled.yml","workflow.disabled.yml"])replace(p,repr(oldK.SOURCES),repr(table));
 for(const p of ["workflow.enabled.yml","workflow.disabled.yml"])replace(p,"name: manager231 DATA recovery then separately authorized remaining NG9 three","name: manager257 DATA recovery then separately authorized remaining NG9 three");
 Object.assign(K,{SOURCES:table,WORKFLOW_SHA:pin(files["workflow.enabled.yml"]).sha256,WRITER_SHA:pin(files["acquire_remaining3_sources.py"]).sha256});
 const mut=(s,ops)=>{for(const[x,y,n=1]of ops){const got=s.split(x).length-1;need(got===n,"Exact R1 local edit "+x.slice(0,90)+" got "+got);s=s.split(x).join(y);}return s;};
 changeFunction("prefix83ValidateFrozenTemplate",s=>mut(s,[
 ["owner.native_owner_agent_number!==231||owner.executor_agent_number!==231||owner.native_fence!==1||owner.native_allocation_event!==8537","owner.native_owner_agent_number!==257||owner.executor_agent_number!==257||owner.native_fence!==2||owner.native_allocation_event!==8753"],
 ["Actual8537 source identity with null live fields required","Actual8753 successor identity with null live fields required"]
 ]));
 changeFunction("prefix83AssertBoundReadiness",s=>mut(s,[
 ["K.NATIVE_ALLOCATION_EVENT!==8537||c.execution_authority.native_allocation_event!==8537||K.ALLOCATION_RECEIPT_BYTES!==5077","K.NATIVE_ALLOCATION_EVENT!==8753||c.execution_authority.native_allocation_event!==8753||K.ALLOCATION_RECEIPT_BYTES!=="+sAllocationBytes()]
 ]));
 function sAllocationBytes(){return c.native_allocation_receipt.bytes;}
 changeFunction("prefix83ManifestScope",s=>mut(s,[
 ["a.native_fence===1&&a.native_owner_agent_number===231&&a.executor_agent_number===231&&K.NATIVE_ALLOCATION_EVENT===8537&&a.native_allocation_event===8537","a.native_fence===2&&a.native_owner_agent_number===257&&a.executor_agent_number===257&&K.NATIVE_ALLOCATION_EVENT===8753&&a.native_allocation_event===8753"],
 ["genuine8537 source allocation and pending live authority","genuine8753 successor allocation and pending live authority"],
 ["eq(c.source_allocation,K.SOURCE_ALLOCATION)&&c.source_allocation.event===8537","eq(c.source_allocation,K.CURRENT_SOURCE_ALLOCATION)&&eq(c.current_execution_successor,K.CURRENT_SOURCE_ALLOCATION)&&eq(c.historical_8537_authority,K.HISTORICAL8537_AUTHORITY)&&c.source_allocation.event===8753"],
 ["complete genuine8537 source-only allocation binding","complete genuine8753 successor source-only allocation and preserved8537 history"]
 ]));
 for(const name of ["prefix83LiveScopeBinding","prefix83FinalGrantBinding"])changeFunction(name,s=>mut(s,[["native_fence:1,executor_agent_number:231","native_fence:2,executor_agent_number:257"]]));
 changeFunction("prefix83ReadinessIdentity",s=>mut(s,[
 ["READY_WAITING_FOR_ROOT231_GRANT","READY_WAITING_FOR_ROOT257_GRANT"],
 ["claim.agentNumber===231&&claim.fence===1","claim.agentNumber===257&&claim.fence===2"],
 ["current genuine231/fence1 claim","current genuine257/fence2 claim"],
 ['ev.actor==="agent:231"&&ev.sender.kind==="agent"&&ev.sender.number===231','ev.actor==="agent:257"&&ev.sender.kind==="agent"&&ev.sender.number===257'],
 ["genuine later231 provider event ","genuine later257 provider event "],
 ["q.fence===1&&q.native_owner_agent_number===231&&q.executor_agent_number===231","q.fence===2&&q.native_owner_agent_number===257&&q.executor_agent_number===257"]
 ]));
 changeFunction("prefix83SerializedHandoff",s=>mut(s,[["recipient_fence:1,recipient_agent_number:231","recipient_fence:2,recipient_agent_number:257"],["fresh current231 coordination","fresh current257 coordination"]]));
 const oldAllocation=span(files["readiness_validator.js"],"prefix83CurrentSourceAllocation");
 replace("readiness_validator.js",oldAllocation,oldAllocation.replace("function prefix83CurrentSourceAllocation(","function prefix83HistoricalSourceAllocation8537(")+input.successor_r1_validator_source+"\n\n");
 changeFunction("PREFIX83_CONFIG_TEMPLATE",()=>"function PREFIX83_CONFIG_TEMPLATE() {\n return "+canon(config).trimEnd()+";\n}\n\n");
 changeFunction("prefix83FixedConstants",()=>"function prefix83FixedConstants() {\n return "+canon(K).trimEnd()+";\n}\n\n");
 const functions=Function(files["readiness_validator.js"]+";return {prefix83FixedConstants,PREFIX83_CONFIG_TEMPLATE,prefix83ValidateFrozenTemplate};")();
 need(eq(functions.prefix83FixedConstants(),K)&&eq(functions.PREFIX83_CONFIG_TEMPLATE(),config),"Actual successor factories");
 need(functions.prefix83ValidateFrozenTemplate(config,K,canon)===true,"Actual inactive successor configuration validation");
 const inverse={...files};
 for(const x of [...edits].reverse()){need(inverse[x.path].split(x.new).length-1===x.count,"Inverse edit multiplicity "+x.path);inverse[x.path]=inverse[x.path].split(x.new).join(x.old);}
 need(Object.keys(before).every(p=>inverse[p]===before[p]),"Every complete outer preimage restored");
 const unchangedR1=["prefix83OperationalPredecessor","prefix83CheckedNg9Prefix","prefix83HistoricalAllocationAndQueue","prefix83RemainingSourceRecords","prefix83SelectedSources","prefix83FinalGrantBinding"];
 for(const n of unchangedR1.filter(n=>n!=="prefix83FinalGrantBinding"))need(span(files["readiness_validator.js"],n)===span(before["readiness_validator.js"],n),"Historical or source semantics unchanged "+n);
 const changedK=Object.keys(K).filter(k=>!Object.hasOwn(oldK,k)||!eq(K[k],oldK[k])).sort();
 return {schema:"manager257-ng9-successor-outer-source-derivation-v1",status:"SOURCE_DERIVED_INDEPENDENT_OUTER_REVIEW_PENDING",files:Object.entries(files).map(([path,content])=>({path,content,encoding:"utf-8",...pin(content)})),edits,changed_constants:changedK,constants:K,source_table:table,whole_preimage_inverse:true,unchanged_native_scope:true,unchanged_source_acquisition_count:24,current_successor:257,current_fence:2,current_source_event:8753,native_calls:0,current_host:null,current_census:null,current_grant:null,monitor_derivation_pending:true};
}
