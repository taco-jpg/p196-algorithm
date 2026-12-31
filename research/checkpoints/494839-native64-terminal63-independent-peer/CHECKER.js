/* Independent text and JSON comparison only. */
function reviewTerminal63(raw){
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

const H={textPin,equal},constants={};for(const m of raw.parent.raw.matchAll(/^([A-Z][A-Z0-9_]*)\s*=\s*(.+)$/gm)){try{const z=m[2];constants[m[1]]=z.startsWith('json.loads(')?JSON.parse(JSON.parse(z.slice(11,-1))):JSON.parse(z);}catch{}}
const a=(function terminal63DataReview(raw,H,parentConstants){
 const checks=[],C=(label,ok)=>checks.push({label,ok:!!ok}),eq=H.equal,J=k=>JSON.parse(raw[k].raw);
 const api=J("api"),g=J("globals"),all={...parentConstants,...g},r=J("record"),m=J("manifest"),a=J("activation"),p=J("publication"),s=J("summary"),run=J("run"),jobs=J("raw_jobs"),normalized=J("normalized_jobs"),artifact=J("artifact"),failure=J("failure"),inv=J("inverse"),selection=J("selection"),ledger=J("ledger");
 const helper=raw.helper.raw;
 C("helper full identity",eq(H.textPin(helper),api.helper));
 C("helper complete inverse",inv.full_after===helper&&eq(inv.after,api.helper)&&eq(inv.before,H.textPin(""))&&inv.operations.length===1&&inv.operations[0].offset===0&&inv.operations[0].before===""&&inv.operations[0].after===helper&&inv.historical_functions_changed===0);
 C("new global source pin",eq(raw.globals.pin,api.global_values));
 C("exact29 new globals",eq(Object.keys(g),api.new_globals)&&Object.keys(g).length===29);
 C("no new global shadow",Object.keys(g).every(k=>!(k in parentConstants)));
 for(const[k,v]of Object.entries(api.inherited_globals))C("inherited exact "+k,eq(v,parentConstants[k]));
 const required=[...new Set(helper.match(/\bNATIVE63_[A-Z0-9_]+\b/g)||[])].sort();
 C("all required globals listed",eq(required,api.required_globals));
 for(const k of required)C("required global bound "+k,Object.hasOwn(all,k));
 const pairs={record:"NATIVE63_PREENTRY_RECORD_PIN",manifest:"NATIVE63_ORIGINAL_MANIFEST_PIN",activation:"NATIVE63_ORIGINAL_ACTIVATION_PIN",publication:"NATIVE63_PREENTRY_INDEX_PIN",summary:"NATIVE63_RECOVERY_SUMMARY_PIN",run:"NATIVE63_ORIGINAL_RUN_METADATA_PIN",normalized_jobs:"NATIVE63_ORIGINAL_JOBS_METADATA_PIN",raw_jobs:"NATIVE63_ORIGINAL_RAW_JOBS_METADATA_PIN",artifact:"NATIVE63_ORIGINAL_ARTIFACT_METADATA_PIN",failure:"NATIVE63_ORIGINAL_FAILURE_PIN"};
 for(const[k,v]of Object.entries(pairs)){C("API exact input "+k,eq(api.inputs[k],raw[k].pin));C("global exact input "+k,eq(all[v],raw[k].pin));}
 C("original source selection binding",eq(raw.selection.pin,all.NATIVE63_SELECTION_PIN));
 C("record literal schema",r.schema==="P196_ROOT_NATIVE63_PREENTRY_RECORD_V1"&&r.status==="ROOT_RECONCILED_COMPLETE_ORIGINAL_ZERO_CONSUMPTION"&&r.repository==="taco-jpg/p196-algorithm");
 for(const[k,n]of[["original_run","NATIVE63_ORIGINAL_RUN"],["original_job","NATIVE63_ORIGINAL_JOB"],["prepared_commit","NATIVE63_ORIGINAL_STAGE"],["activation_commit","NATIVE63_ORIGINAL_HEAD"],["expected_parent","NATIVE63_ORIGINAL_CHECKPOINT_PARENT"],["controller","NATIVE63_ORIGINAL_CONTROLLER_PIN"],["manifest","NATIVE63_ORIGINAL_MANIFEST_PIN"],["activation","NATIVE63_ORIGINAL_ACTIVATION_PIN"],["selection","NATIVE63_SELECTION_PIN"],["original_run_metadata","NATIVE63_ORIGINAL_RUN_METADATA_PIN"],["original_jobs_metadata","NATIVE63_ORIGINAL_JOBS_METADATA_PIN"],["file_index","NATIVE63_PREENTRY_INDEX_PIN"]])C("record exact "+k,eq(r[k],all[n]));
 C("original generation and attempt",r.run_number===63&&r.run_attempt===1);
 C("manifest exact original context",m.schema==="P196_NATIVE63_FROZEN_PREENTRY_CONTINUATION_MANIFEST_V1"&&m.inspected_head===all.NATIVE63_ORIGINAL_CHECKPOINT_PARENT&&eq(m.subjects,selection.subjects));
 C("provider1073 unchanged",m.providers.length===1073&&m.provider_count===1073&&all.NATIVE63_PROVIDER_COUNT===1073&&r.accepted_registry_before===all.NATIVE63_REGISTRY_PIN.git_blob&&r.accepted_registry_after===r.accepted_registry_before);
 C("consumed756 unchanged",ledger.count===756&&new Set(ledger.consumed_source_ids).size===756&&eq(raw.ledger.pin,all.NATIVE63_CUMULATIVE_PIN)&&r.cumulative_consumption_before===all.NATIVE63_CUMULATIVE_PIN.git_blob&&r.cumulative_consumption_after===r.cumulative_consumption_before);
 const ids=m.subjects.map(x=>x.source.git_blob);
 C("exact71 source IDs",eq(ids,all.NATIVE63_TARGETS)&&ids.length===71&&new Set(ids).size===71);
 C("source audit and byte counts",m.subjects.reduce((z,x)=>z+x.audits.length,0)===542&&m.subjects.reduce((z,x)=>z+x.source.bytes,0)===1131729);
 C("none of71 consumed",ids.every(x=>!ledger.consumed_source_ids.includes(x)));
 C("activation exact generation",a.schema==="P196_ROOT_NATIVE63_ACTIVATION_V1"&&a.status==="ROOT_ACTIVATE_NATIVE63_TERMINAL_CONTINUATION"&&eq(a.target_git_blobs,ids)&&a.manifest_sha256===raw.manifest.pin.sha256&&a.root_authorized_original===true&&a.expected_plan_parent===all.NATIVE63_ORIGINAL_STAGE);
 for(const[k,n]of[["selection_pin","NATIVE63_SELECTION_PIN"],["continuation_pin","NATIVE63_CONTINUATION_PIN"],["offline_history_pin","NATIVE63_ORIGINAL_OBSERVATION_PIN"],["current_execution_authority","NATIVE63_AUTHORITY_PIN"],["archive_input_transport","NATIVE63_ARCHIVE_TRANSPORT_PIN"]])C("activation exact "+k,eq(a[k],all[n]));
 C("run exact terminal identity",run.id===all.NATIVE63_ORIGINAL_RUN&&run.head_sha===all.NATIVE63_ORIGINAL_HEAD&&run.head_branch==="main"&&run.event==="push"&&run.workflow_id===472486473&&run.run_number===63&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="failure"&&run.repository.full_name==="taco-jpg/p196-algorithm");
 C("sole full original job",jobs.total_count===1&&jobs.jobs.length===1&&Object.keys(normalized).length===1&&normalized.jobs.length===1);
 const job=jobs.jobs[0];C("job identity",job.id===all.NATIVE63_ORIGINAL_JOB&&job.run_id===run.id&&job.head_sha===run.head_sha&&job.run_attempt===1&&job.status==="completed"&&job.conclusion==="failure"&&job.name==="originals");
 const projection=Object.fromEntries(["id","name","status","conclusion","run_id"].map(k=>[k,job[k]]));projection.logs_url=null;projection.steps=job.steps.map(st=>Object.fromEntries(["name","status","conclusion","number"].map(k=>[k,st[k]])));
 C("exact normalized job projection",eq(normalized,{jobs:[projection]}));
 C("step numbers and outcomes",eq(job.steps.map(x=>x.number),[1,2,3,4,5,10,11])&&job.steps.every(x=>x.status==="completed")&&eq(job.steps.map(x=>x.conclusion),["success","success","success","failure","success","success","success"]));
 C("failure and evidence-preservation step names",job.steps[3].name==="Restore exact providers and verify selected new sources"&&job.steps[4].name==="Preserve original receipts, full logs, exact sources, and candidate objects");
 const archive={git_blob:r.original_artifact.git_blob,bytes:all.NATIVE63_ORIGINAL_ARTIFACT_BYTES,sha256:all.NATIVE63_ORIGINAL_ARTIFACT_SHA256};
 C("archive record exact",eq(r.original_artifact,{id:all.NATIVE63_ORIGINAL_ARTIFACT_ID,...archive})&&eq(p.archive,archive)&&eq(s.archive,archive));
 C("artifact exact original metadata",artifact.id===all.NATIVE63_ORIGINAL_ARTIFACT_ID&&artifact.size_in_bytes===20636410&&artifact.size_in_bytes===archive.bytes&&artifact.digest==="sha256:"+archive.sha256&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.name==="p196-494839-native311-"+run.id+"-1");
 C("publication exact schema and metadata",p.schema==="P196_NATIVE63_ORIGINAL_MEMBER_MANIFEST_V1"&&eq(p.metadata,g.NATIVE63_ORIGINAL_RECOVERY_METADATA)&&eq(p.members,g.NATIVE63_ORIGINAL_MEMBERS)&&eq(p.summary,raw.summary.pin)&&p.canonical_adoption===false);
 for(const k of ["original_run","original_job","original_head","artifact_id"])C("publication summary identity "+k,p[k]===s[k]&&p[k]===({original_run:run.id,original_job:job.id,original_head:run.head_sha,artifact_id:artifact.id})[k]);
 C("all262 unique original members",p.members.length===262&&new Set(p.members.map(x=>x.name)).size===262&&r.original_member_count===262&&s.original_member_count===262);
 for(const x of p.members){C("exact pinned original member "+x.name,eq(x,g.NATIVE63_ORIGINAL_MEMBERS.find(y=>y.name===x.name)));C("safe immutable member name "+x.name,!x.name.startsWith("/")&&!x.name.split("/").includes("..")&&typeof x.git_blob==="string"&&/^[0-9a-f]{40}$/.test(x.git_blob)&&Number.isInteger(x.bytes)&&x.bytes>=0&&/^[0-9a-f]{64}$/.test(x.sha256));}
 C("no current source folders or batch",!p.members.some(x=>x.name==="BATCH_RECEIPT.json"||/^source_[0-9]+\//.test(x.name)));
 C("absent-batch qualification retained",s.batch_present===false&&s.original_result_statuses===null&&s.original_uninvoked_count===null&&eq(s.original_consumption_files,[]));
 const failMember=p.members.find(x=>x.name==="CONTROLLER_FAILURE.json");
 C("failure member exact",eq(r.failure,failMember)&&eq({git_blob:failMember.git_blob,bytes:failMember.bytes,sha256:failMember.sha256},raw.failure.pin)&&eq(failure,s.original_controller_failure));
 C("failed KeyError and zero consumption",failure.error_type==="KeyError"&&failure.automatic_retry_allowed===false&&eq(failure.consumed_sources,[])&&eq(failure.frames,[{file:"controller.py",function:"<module>",line:36967},{file:"controller.py",function:"main63",line:36926},{file:"controller.py",function:"guard63",line:36724},{file:"controller.py",function:"continuation62_guard",line:32760}]));
 const controller=raw.parent.raw,start=controller.indexOf("def main63():\n"),end=controller.indexOf("\nif __name__",start),main=controller.slice(start,end);
 C("exact failed controller",eq(raw.parent.pin,g.NATIVE63_ORIGINAL_CONTROLLER_PIN));
 C("guard before every entry",main.indexOf("guard63(")>=0&&main.indexOf("guard63(")<main.indexOf("install_runtime(")&&main.indexOf("install_runtime(")<main.indexOf("restore(")&&main.indexOf("restore(")<main.indexOf("invoke("));
 C("original failed line exact",controller.split("\n")[32759].includes('"current_overlay":groups[current["packet"]]["current_overlay"]'));
 const expected=m.subjects.map((x,index)=>({index,module:x.module,source:x.source,classification:"UNINVOKED_PREENTRY_STOP",original_invocations:0}));
 C("all71 exact zero-invocation dispositions",eq(r.dispositions,expected));
 C("no source or provider entry",r.original_batch===null&&r.original_controller_invocations===1&&r.source_invocations===0&&r.accepted_provider_invocations===0&&eq(r.source_consumption_files,[])&&eq(r.source_olean_objects,[])&&r.all_selected_sources_uninvoked===true&&r.source_admission===false&&r.canonical_adoption===false);
 C("exact unchanged baseline counts",eq(r.counts,{selected:71,uninvoked:71,consumed:0,new_accepted:0,accepted_before:1073,accepted_after:1073,consumed_before:756,consumed_after:756}));
 C("recovery only identity",s.schema==="P196_NATIVE63_ORIGINAL_EVIDENCE_RECOVERY_V1"&&s.recovery_run===g.NATIVE63_RECOVERY_RUN&&s.recovery_head===g.NATIVE63_RECOVERY_HEAD&&r.recovery.run===s.recovery_run&&r.recovery.head===s.recovery_head&&r.recovery.job===g.NATIVE63_RECOVERY_JOB&&r.recovery.commit===g.NATIVE63_RECOVERY_PUBLICATION_COMMIT&&eq(r.recovery.summary,raw.summary.pin));
 C("recovery no original reentry",s.recovery_compiler_calls===0&&s.recovery_provider_calls===0&&s.original_run_rerun===false&&s.canonical_adoption===false&&r.recovery.source_invocations===0&&r.recovery.provider_invocations===0&&r.recovery.original_reruns===0);
 C("CP518 and detached-publication roles distinct",g.NATIVE63_EVIDENCE_COMMIT==="d51ce94dbd4831fbee0302af5e5de3529d799c97"&&g.NATIVE63_RECOVERY_PUBLICATION_COMMIT==="75f75c8d6987598da2f62cef0848a147659d4c6b"&&g.NATIVE63_EVIDENCE_COMMIT!==r.recovery.commit);
 C("no source/provider/runtime calls in helper",!/\b(?:install_runtime|restore|invoke)\s*\(/.test(helper.replaceAll('"install_runtime("',"").replaceAll('"restore("',"").replaceAll('"invoke("',"")));
 return checks;
})(raw,H,constants),b=(function terminal63RemainingFields(raw,H){
 const Cx=[],C=(label,ok)=>Cx.push({label,ok:!!ok}),eq=H.equal,J=k=>JSON.parse(raw[k].raw);
 const r=J("record"),m=J("manifest"),old=J("archived62"),api=J("api"),g=J("globals"),pub=J("publication"),helper=raw.helper.raw,parent=raw.parent.raw;
 C("complete1073 provider dictionary preservation",eq(m.providers,old.providers));
 C("all actual71 dictionaries preserved",eq(m.subjects,old.subjects));
 C("measured failure full required fields",r.measured_failure.error_type==="KeyError"&&r.measured_failure.function==="continuation62_guard"&&r.measured_failure.line===32760&&r.measured_failure.field==="current_overlay"&&r.measured_failure.first_missing_group==="R13"&&eq(r.measured_failure.same_missing_optional_field_groups,["R13","R14"]));
 C("exact no-entry evidence record",eq(r.no_entry_evidence,{complete_artifact:true,source_consumed_markers:0,source_directories:0,control_call:"main63 -> guard63 -> continuation62_guard",guard_call_precedes:["install_runtime","restore","invoke"],outcome:"No selected source or accepted provider was invoked. Absence of a batch is retained explicitly; no PASS or REJECTED source result is synthesized."}));
 C("new helper nonshadowing name",!parent.includes("def original63_preentry_evidence_guard(")&&helper.startsWith("def original63_preentry_evidence_guard("));
 C("exact metadata run copy",eq(pub.metadata.ORIGINAL_RUN_json??pub.metadata["ORIGINAL_RUN.json"],raw.run.pin));
 C("exact metadata raw jobs copy",eq(pub.metadata["ORIGINAL_JOBS.json"],raw.raw_jobs.pin));
 C("exact metadata artifact copy",eq(pub.metadata["ORIGINAL_ARTIFACT.json"],raw.artifact.pin));
 C("archived recovery code reviewed pin",pub.metadata["recover_original.py"].git_blob==="0c90299852fd43673e7621296cc24c1e47576b02");
 C("archived recovery workflow reviewed pin",pub.metadata["RECOVERY_WORKFLOW.yml"].git_blob==="62e7a06d2b78e5c6798ffb0d11dfcc7c2d897a60");
 C("physical and publication roles declared",api.roles.physical_evidence_commit===g.NATIVE63_EVIDENCE_COMMIT&&api.roles.recovery_publication_commit===g.NATIVE63_RECOVERY_PUBLICATION_COMMIT);
 C("distinct earlier raw and adoption roles preserved",api.roles.canonical61_raw_evidence==="307c5cbef01d4efb87a55c9acfbe9dadad518b53"&&api.roles.canonical61_adoption==="0cb91b07205c8733d4381b64dae7c2926854925c");
 C("four evidence output copies",["PREVIOUS_NATIVE63_RECORD.json","PREVIOUS_NATIVE63_PUBLICATION.json","PREVIOUS_NATIVE63_RECOVERY_SUMMARY.json","PREVIOUS_NATIVE63_FAILURE.json"].every(x=>helper.includes('(OUT/"'+x+'").write_bytes(')));
 C("exact return shape",helper.trimEnd().endsWith("return expected"));
 C("no old guard calls",!/\b(?:guard63|continuation62_guard|original62_preentry_evidence_guard)\s*\(/.test(helper.replaceAll('"guard63("',"")));
 return Cx;
})(raw,H);const checks=[...a,...b];return {schema:'P196_NATIVE64_TERMINAL63_INDEPENDENT_CHECKS_V1',count:checks.length,failures:checks.filter(x=>!x.ok),checks};
}
