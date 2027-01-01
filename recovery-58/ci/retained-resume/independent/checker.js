return function(H,inputRaw,R){
const I=JSON.parse(inputRaw),checks=[],models=[];
const need=(x,label)=>{checks.push({label,pass:!!x});if(!x)throw Error(label);};
const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
const same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),compact=x=>JSON.stringify(norm(x))+"\n";
need(I.schema==="p196.union.independent-retained-resume-review.inputs.v1","schema");
need(same(Object.keys(R).sort(),I.roles.map(x=>x.role).sort()),"exact13-role-domain");
for(const x of I.roles)need(typeof R[x.role]==="string"&&same(H.pin(R[x.role]),x.identity),"whole-input:"+x.role);
const c=JSON.parse(R.configuration),o=JSON.parse(R.old_configuration),d=JSON.parse(R.Root_diagnosis),b=JSON.parse(R.budget);
for(const [k,r]of [["original_adapter","old_adapter"],["original_configuration","old_configuration"],["original_tests","old20_tests"]])need(same(c[k],H.pin(R[r])),"literal-prior:"+k);
for(const k of ["cpu_seconds","address_space_bytes","stack_bytes","local_file_bytes","local_total_bytes","max_blob_writes","max_blob_bytes","wall_seconds","expanded_bytes","part_bytes","logical_pair_bytes"])need(c.limits[k]===o.limits[k],"literal-resource:"+k);
need(c.limits.max_blob_bytes===100663296&&c.limits.local_total_bytes===2147483648&&c.limits.max_blob_writes===768,"unchanged96MiB2GiB768");
need(c.latest_derivative.artifact===18392645195&&o.original.artifact===18390681241&&c.original_archive.git_blob==="765b7dc89c5938870099f1bb9849c967c5d46f71","distinct-derivative-original-uncertain-identity");
for(const [path,row]of Object.entries(c.inner_wrapper.members)){const m=d.inventory.find(x=>x.path===path);need(!!m&&same(row.identity,m.identity)&&row.maximum_bytes===m.identity.bytes&&row.crc32===m.crc32,"complete-inner-identity-CRC:"+path);}
need(d.inventory.length===12&&Object.keys(c.outer_wrapper.members).length===8,"wrapper-domains12and8");
need(same(H.pin(compact(d)),c.outer_wrapper.members["failure-inspection.json"].identity),"canonical-diagnostic6126");
need(same(H.pin(compact(d.journal)),c.outer_wrapper.members["request-journal.json"].identity),"canonical-diagnostic-journal");
for(const [p,k]of [[c.retained_paths.failure,"record"],[c.retained_paths.journal,"journal"]])need(same(H.pin(d.selected[p].complete_utf8),c.historical_failure[k]),"whole-retained-record:"+k);
const f=JSON.parse(d.selected[c.retained_paths.failure].complete_utf8),j=JSON.parse(d.selected[c.retained_paths.journal].complete_utf8);
need(same(f.journal,j)&&f.status==="FAILED_OR_INCOMPLETE"&&same(f.published,{}),"failure-kept-literal");
need(j.immutable_blob_create_intents===1&&j.immutable_blob_readbacks===0&&j.pending_immutable_write.state==="INTENT_NO_RETRY"&&same(j.pending_immutable_write.identity,c.original_archive),"uncertain-create-not-promoted");
const required=[
'C.reconstruct_pairs(selected,old_cfg)','C.verify_pair_semantics(','C.replay_literal_collector(selected,old_cfg,deadline)',
'C.decode_original_archive(original_raw,old_cfg)','C.verify_member_pins(selected,old_cfg)',
'regular==set(expected)','len(names)==len(set(names))','amount==info.file_size and crc&0xffffffff==info.CRC',
'outer_expanded+inner_expanded+expanded<=limits["expanded_bytes"]','len(selected)==42','==2085',
'i.orig_filename==i.filename','O.ordinary_member(i)','M.J["pending_immutable_write"] is None',
'len(O.encoded({"content":raw.decode("utf-8"),"encoding":"utf-8"}))<=MAX_POST_BYTES',
'part["offset"]==position','len(block)==min(RAW_PART_BYTES,record["whole"]["bytes"]-position)',
'base64.b64encode(block)+b"\\n"==text','pin(block)==part["raw_identity"]','part["end"]==position+len(block)',
'pin(body)==record["whole"]','postproposal["Root_closed_custody_acknowledgment.json"]=None',
'type(x[key]) is int','type(part["offset"]) is int and type(part["end"]) is int',
'set(DELIVERIES)==set(BUDGET["roles"])-{"custody-failure.json"}'
];
for(const s of required)need(R.adapter.includes(s),"source-boundary:"+s);
for(const s of ["C.main(","C.fetch_original_metadata(","C.retain_original_archive(","C.retain_pairs(","binary=True"])need(!R.adapter.includes(s),"excluded-old-entry:"+s);
need(R.literal_network_zip.includes('parsed.netloc=="api.github.com" and url.startswith(API+"/")')&&R.literal_transport.includes('O.need(get_exact_git_blob(expected)==raw'),"literal-authentication-and-readback");
need(R.old_adapter.includes('need(remaining>=120,')&&R.old_adapter.includes('status=I.main()')&&R.old_adapter.includes('signal.alarm(max(1,remaining))'),"nested-collector-deadline-preserved");
for(const k of ["Root_INPUT","Root_formatting_authority","production_DATA","current_owner_admission"])need(c[k]===null,"ungranted:"+k);
need(c.native_acceptance===false&&c.ref_updates===0,"inert-native-and-refs");

const rows={};function add(role,bytes,force=false,transport=null){need(!Object.hasOwn(rows,role),"unique-budget:"+role);const t=transport??(force||bytes>131072?"base64":"utf8");rows[role]={bytes,transport:t,posts:t==="utf8"?1:Math.max(1,Math.ceil(bytes/786432))};}
for(const [r,n]of [["archives/latest-derivative.zip",c.latest_derivative.bytes],["archives/retained-failure-wrapper.zip",c.inner_wrapper.bytes],["archives/original-inspection.zip",c.original_archive.bytes]])add(r,n,true);
for(const [n,r]of Object.entries(c.outer_wrapper.members))if(n!=="retained-failure-wrapper.zip")add("outer-members/"+n,r.maximum_bytes);
for(const [n,r]of Object.entries(c.inner_wrapper.members))if(n!==c.retained_paths.original_zip)add("inner-members/"+n,r.maximum_bytes);
for(const r of Object.values(o.report_members))add("original-members/"+r.path,r.identity.bytes);
for(const [n,id]of Object.entries(o.supporting_members))add("original-members/"+n,id.bytes);
let offset=0;for(let i=0;i<o.pair_payload.part_count;i++){const n=Math.min(o.pair_payload.part_bytes,o.pair_payload.whole.bytes-offset);add("original-members/"+o.pair_payload.part_directory+"/"+String(i).padStart(4,"0")+".bin",n,true);offset+=n;}
for(const n of ["run","job","artifact"])add("providers/latest-"+n+".json",131072);
for(const n of ["Root-INPUT.json","configuration.json"])add("inputs/"+n,131072);
for(const n of ["literal12.json","literal20.json","resume24.json"])add("inputs/"+n,1048576);
for(const [r,n]of Object.entries(c.publication_reserves))add(r,n.maximum_bytes,false,n.transport);
need(same(rows,b.roles),"complete79-row-independent-budget");
need(Object.keys(rows).length===79&&Object.values(rows).reduce((a,r)=>a+r.posts,0)===607&&Object.values(rows).reduce((a,r)=>a+r.bytes,0)===430315015,"607posts430315015bytes");
need(offset===101369206&&o.pair_payload.part_count===25,"all25-original-pair-parts");
need(Object.entries(rows).filter(([k])=>k.startsWith("original-members/"+o.pair_payload.part_directory+"/")).reduce((a,[,r])=>a+r.posts,0)===145,"145-pair-subparts");
for(const [r,v]of Object.entries(rows))need(v.bytes<=100663296&&v.posts>=1,"per-role-physical-bound:"+r);
const wire=(JSON.stringify({content:"A".repeat(1048576)+"\n",encoding:"utf-8"})+"\n").length;
need(wire===1048612&&wire<=1048640,"exact-complete-max-POST");
const names=[...R.tests.matchAll(/^    def (test[0-9]{2}_[a-z0-9_]+)\(self\):/gm)].map(x=>x[1]);
need(names.length===24&&new Set(names).size===24&&names.every((n,i)=>n.startsWith("test"+String(i+1).padStart(2,"0")+"_")),"all24-complete-methods");
for(const s of ["A.decode_wrapper(","A.configuration_budget(","A.publication_plan(","A.deliver(","A.reconstruct_delivery(","A.derivative_metadata(","A.root_scope(","A.failure_records(","A.validate_resume_cases(","A.once(","original_module.pair_call("])need(R.tests.includes(s),"real-local-fixture-call:"+s);
let prev=-1;for(const s of ["test_publish_measurement.py --out","test_archive_inspection.py --out","test_resume_retained.py --out","resume_retained.py \\"]){const p=R.workflow.indexOf(s);need(p>prev,"caller-order:"+s);prev=p;}
need(R.workflow.includes("permissions: {}")&&R.workflow.includes("actions: read")&&R.workflow.includes("contents: write")&&R.workflow.includes("persist-credentials: false"),"explicit-caller-permissions");
need((R.workflow.match(/P196_EVIDENCE_TOKEN:/g)||[]).length===1&&R.workflow.indexOf("P196_EVIDENCE_TOKEN:")>R.workflow.indexOf("Run twenty-four exact"),"token-only-resume-step");
need(R.workflow.includes("if: always()")&&R.workflow.includes("include-hidden-files: true")&&R.workflow.split("__ROOT_INPUT_PIN_JSON__").length===3,"preservation-and-two-unbound-pins");
for(const r of ["adapter","configuration","tests"])need(R.workflow.includes(H.pin(R[r]).git_blob)&&R.renderer.includes(H.pin(R[r]).git_blob),"caller-pin:"+r);
const render=new Function(R.renderer)(),sources={configuration:R.configuration,adapter:R.adapter,tests:R.tests,workflow_template:R.workflow};
need(render(H,null,null,null,"interface")===R.interface,"literal-renderer-interface");models.push({name:"actual-interface-only",pass:true});

function refuses(name,src,raw,pin,re){let error=null;try{render(H,src,raw,pin,"render");}catch(e){error=String(e);}need(error!==null&&re.test(error),"renderer-negative:"+name);models.push({name,pass:true,error});}
refuses("no-genuine-input",sources,null,null,/GENUINE/);
refuses("missing-source",{},null,null,/FOUR_WHOLE/);
refuses("extra-source",{...sources,extra:""},null,null,/FOUR_WHOLE/);
refuses("changed-source",{...sources,adapter:R.adapter+"\n"},null,null,/WHOLE_SOURCE/);
for(const [name,raw,re]of [["duplicate",'{"x":1,"x":2}',/ROOT_DUPLICATE_KEY/],["escaped-duplicate",'{"x":1,"\\u0078":2}',/ROOT_DUPLICATE_KEY/],["float",'{"x":1.0}',/ROOT_CANONICAL_NONNEGATIVE_INTEGER/],["exponent",'{"x":1e0}',/ROOT_CANONICAL_NONNEGATIVE_INTEGER/],["negative",'{"x":-1}',/ROOT_CANONICAL_NONNEGATIVE_INTEGER/],["unsafe",'{"x":9007199254740992}',/ROOT_SAFE_INTEGER/],["nonfinite",'{"x":NaN}',/ROOT_CANONICAL_NONNEGATIVE_INTEGER/],["trailing",'{}x',/ROOT_TRAILING/],["no-authority",'{"status":"SYNTHETIC_REVIEW_REFUSAL_ONLY"}',/EXACT_DERIVATIVE_ONLY_ROOT_SCOPE/]])refuses(name,sources,raw,H.pin(raw),re);
for(const total of [0,1,786431,786432,786433,4194304,71074329,100663296]){const count=Math.max(1,Math.ceil(total/786432));let end=0;for(let i=0;i<count;i++){const n=Math.min(786432,total-end);need(n>=0&&4*Math.ceil(n/3)+1<=1048577,"qualified-interval-part:"+total+":"+i);end+=n;}need(end===total,"qualified-interval-total:"+total);models.push({name:"qualified-interval-"+total,pass:true,parts:count});}
need(768<=c.limits.max_blob_writes&&!(769<=c.limits.max_blob_writes),"qualified768769-write-bound");models.push({name:"qualified768769-write-bound",pass:true});
const payload=H.utf8("x".repeat(786431)+"雪流tail"),joined=new Uint8Array(payload.length);joined.set(payload.slice(0,786432));joined.set(payload.slice(786432),786432);
need(H.sha256(joined)===H.sha256(payload)&&joined.length===payload.length,"qualified-multibyte-partition");models.push({name:"qualified-multibyte-partition",pass:true});
return JSON.stringify({schema:"p196.union.independent-retained-resume-source-review.v1",status:"PASS_BOUNDED_SOURCE_AND_CALLER_NO_SUBMITTED_CORRECTION",condition_count:checks.length,qualified_JS_models:models.length,whole_input_count:I.roles.length,whole_input_bytes:I.roles.reduce((a,x)=>a+x.identity.bytes,0),budget:{roles:79,maximum_posts:607,maximum_raw_bytes:430315015,original_pair_parts:25,pair_bridge_posts:145,raw_part_bytes:786432,max_base64_part:1048577,max_complete_POST:1048612,POST_cap:1048640,blob_cap:100663296,evidence_cap:2147483648,write_cap:768},checks,models,
authorship_disclosure:"Reviewer authored the reused cc519 custody adapter. Independent scope is Intake's new retained-copy adapter, configuration,24 cases, workflow and renderer; unchanged prior semantics are reused, not newly independently certified.",
qualification:"Static source/identity checks and qualified JS models only. Python12+20+24, actual derivative acquisition, archive semantics, publication and runtime completion remain pending. No genuine Root INPUT or positive authority render was supplied. The prior uncertain whole CREATE remains un-retried; genuine Root custody acknowledgment and formatting approval remain separate.",
original_endpoint_requests:0,derivative_endpoint_requests:0,ref_updates:0,Python_execution:null,actual_custody:null,formatting_authority:null,native_acceptance:null},null,2)+"\n";
};