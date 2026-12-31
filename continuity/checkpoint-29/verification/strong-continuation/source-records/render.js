return function renderStrongController(H,templateRaw,resultRaw,configRaw,sourceAdoptionRaw,authorityRaw,actualController){
"use strict";
const checks=[],ck=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error("STRONG_RENDER:"+id);};
function strict(raw){let i=0,nodes=0;function ws(){while(/\s/.test(raw[i]??"")&&i<raw.length)i++;}function str(){const start=i++;while(i<raw.length){if(raw[i]==="\\"){i+=2;continue;}if(raw[i++]==='"')return JSON.parse(raw.slice(start,i));}throw Error("JSON_STRING");}function val(depth){if(++nodes>100000||depth>128)throw Error("JSON_BOUND");ws();const c=raw[i];if(c==='"')return str();if(c==="{"){i++;ws();const out=Object.create(null),seen=new Set();if(raw[i]==="}"){i++;return out;}while(true){ws();if(raw[i]!=='"')throw Error("JSON_KEY");const key=str();if(seen.has(key))throw Error("DUPLICATE_JSON_KEY");seen.add(key);ws();if(raw[i++]!==":")throw Error("JSON_COLON");out[key]=val(depth+1);ws();const d=raw[i++];if(d==="}")return out;if(d!==",")throw Error("JSON_DELIMITER");}}if(c==="["){i++;ws();const out=[];if(raw[i]==="]"){i++;return out;}while(true){out.push(val(depth+1));ws();const d=raw[i++];if(d==="]")return out;if(d!==",")throw Error("JSON_DELIMITER");}}const m=/^(?:true|false|null|-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)/.exec(raw.slice(i));if(!m)throw Error("JSON_VALUE");i+=m[0].length;const v=JSON.parse(m[0]);if(typeof v==="number"&&!Number.isFinite(v))throw Error("NONFINITE_JSON");return v;}const v=val(0);ws();if(i!==raw.length)throw Error("JSON_TRAILING");return v;}
function canon(v){if(Array.isArray(v))return v.map(canon);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]));return v;}
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=p=>p&&Object.keys(p).length===3&&Number.isSafeInteger(p.bytes)&&p.bytes>0&&/^[0-9a-f]{40}$/.test(p.git_blob)&&/^[0-9a-f]{64}$/.test(p.sha256),pair=p=>p&&eq(Object.keys(p).sort(),["commit","tree"])&&Object.values(p).every(x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x));
const R=strict(resultRaw),C=strict(configRaw),AD=strict(sourceAdoptionRaw),A=strict(authorityRaw);
ck("exact-template",H.pin(templateRaw).git_blob==="aa1fa233a83aeaa4125a4bbba8f8eff12d69e2ba"&&H.pin(templateRaw).bytes===40363);
ck("exact-binding-derivation",H.pin(resultRaw).git_blob==="5c8fa60682536de4943951b241daec08b5308ba6"&&R.status==="PASS_COMPLETE_SOURCE_BINDING_DERIVATION"&&R.whole_binding_inverse===true&&R.conditions===77&&R.checks.every(x=>x.pass===true));
ck("genuine-config",H.pin(configRaw).git_blob==="212bed28d479db304ae6e2426040310384471c3f"&&eq(H.pin(configRaw),R.donor_configuration));
ck("genuine-source-adoption",H.pin(sourceAdoptionRaw).git_blob==="2f1a80763e94a6e37a1d9002832ef8c5b14d9afe"&&AD.status==="ROOT_SOURCE_ACCEPTED_GENUINE_DONOR_DATA_BOUND_ACTUAL_NATIVE_PENDING");
ck("exact-authority-kind",A.schema==="p196.full-strong-progress.main-execution-authorization.v1"&&A.status==="ROOT_AUTHORIZED_SINGLE_STRONG_POLICY_FULL_CONTINUATION"&&A.executor==="879"&&A.repository==="taco-jpg/p196-algorithm"&&A.mode==="same-strong-policy-build-progress");
ck("exact-current-binding",eq(A.binding,R.current_binding)&&A.binding.git_blob==="e350b1eb73bdc61234f9e8aa69421b25222eec37");
ck("exact-source-candidate",eq(A.candidate,C.candidate)&&A.source_state_sha256===R.source_fingerprint_sha256&&eq(A.expected_counts,C.source_counts)&&eq(A.compiler_policy,C.runtime_key.compiler_policy));
ck("exact-controller",pair(actualController)&&eq(A.controller,actualController)&&actualController.tree==="25a492bb4435a9c1d48a828e94db298a24c8e334");
ck("genuine-preceding-main",pair(A.main_before)&&A.branch==="refs/heads/main"&&A.workflow_path===".github/workflows/verify-final-integrated-migration.yml");
ck("exact-donor-authorization",eq(A.progress_donor,C)&&eq(A.donor_DATA,C.original_DATA)&&A.compilation_progress_only===true&&A.fresh_official_replays_required===7492&&A.accepted_unchanged_count_required===0&&A.inherited_replay_acceptance===false);
ck("exact-single-strong-attempt",A.single_run===true&&A.attempt===1&&A.native_acceptance===false&&A.cache_restore_allowed===true&&A.cache_fallback_allowed===false&&A.prior_probe_success_required===false);
ck("Root-approval-pins",eq(A.root_source_approval,H.pin(sourceAdoptionRaw))&&pin(A.root_input_approval)&&pin(A.ownership_receipt));
ck("ownership-domains",A.ownership&&eq(Object.keys(A.ownership).sort(),["assembly","organization","transport"]));
for(const [name,e]of Object.entries(A.ownership)){ck("ownership/"+name,eq(Object.keys(e).sort(),["fence","owner","task_id"])&&e.owner==="879"&&Number.isSafeInteger(e.fence)&&e.fence>0&&typeof e.task_id==="string"&&/^[A-Za-z0-9][A-Za-z0-9_-]{0,199}$/.test(e.task_id));}
const P=A.provider;ck("exact-provider-shape",P&&eq(Object.keys(P).sort(),["actor","actor_id","owner_id","repository_id"])&&typeof P.actor==="string"&&/^[A-Za-z0-9][A-Za-z0-9_-]{0,99}$/.test(P.actor)&&["actor_id","repository_id","owner_id"].every(k=>typeof P[k]==="string"&&/^[1-9][0-9]{0,19}$/.test(P[k])));
const lower=Date.parse(A.not_before_utc),upper=Date.parse(A.execution_expires_at_utc);
ck("finite-grant-shape",typeof A.not_before_utc==="string"&&typeof A.execution_expires_at_utc==="string"&&/(Z|[+-][0-9]{2}:[0-9]{2})$/.test(A.not_before_utc)&&/(Z|[+-][0-9]{2}:[0-9]{2})$/.test(A.execution_expires_at_utc)&&Number.isFinite(lower)&&Number.isFinite(upper)&&upper>lower&&upper-lower<=7*3600*1000&&A.lease_receipts_are_separate===true);
const ab=H.utf8(authorityRaw);ck("authority-size",ab.length>0&&ab.length<=65536);
function base64(bytes){const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let out="";for(let i=0;i<bytes.length;i+=3){const a=bytes[i],b=bytes[i+1],c=bytes[i+2],n=(a<<16)|((b??0)<<8)|(c??0);out+=alphabet[(n>>>18)&63]+alphabet[(n>>>12)&63]+(b===undefined?"=":alphabet[(n>>>6)&63])+(c===undefined?"=":alphabet[n&63]);}return out;}
const encoded=base64(ab),fragments=[];for(let i=0;i<encoded.length;i+=10000)fragments.push(encoded.slice(i,i+10000));ck("authorization-fragment-bounds",fragments.length>0&&fragments.length<=9&&fragments.every(x=>x.length>0&&x.length<=10000));
const values={
 "@@CANDIDATE_COMMIT@@":C.candidate.commit,"@@CANDIDATE_TREE@@":C.candidate.tree,
 "@@BINDING_SHA256@@":R.current_binding.sha256,"@@POLICY_AUTHORIZATION_SHA256@@":H.pin(authorityRaw).sha256,
 "@@CONTROL_COMMIT@@":actualController.commit,"@@CONTROL_TREE@@":actualController.tree,
 "@@MAIN_BEFORE_COMMIT@@":A.main_before.commit,"@@MAIN_BEFORE_TREE@@":A.main_before.tree,
 "@@ACTOR@@":P.actor,"@@ACTOR_ID@@":P.actor_id,"@@REPOSITORY_ID@@":P.repository_id,"@@OWNER_ID@@":P.owner_id,
 "@@AUTH_FRAGMENT_ENV@@":fragments.map((x,i)=>"          P196_AUTH_"+String(i).padStart(2,"0")+": '"+x+"'").join("\n"),
 "@@AUTH_FRAGMENT_COUNT@@":String(fragments.length)
};
let workflow=templateRaw;
for(const [key,value]of Object.entries(values)){ck("required-placeholder/"+key,workflow.includes(key));workflow=workflow.replaceAll(key,value);}
ck("no-unresolved-placeholder",!workflow.includes("@@"));
const runs=[...workflow.matchAll(/^        run: \|\n((?:          .*\n|\n)*)/gm)].map(m=>{const lines=m[1].split("\n");if(lines[lines.length-1]==="")lines.pop();return lines.map(l=>l.slice(10)).join("\n");});
ck("every-run-block-fits",runs.length===13&&runs.every(r=>r.length<=21000));
ck("exact-strong-cache-mechanism",workflow.includes("P196_COMPILER_EXECUTION_MODE: same-strong-policy-build-progress")&&workflow.split("actions/cache/restore@v4").length-1===1&&workflow.includes(C.cache_key)&&!workflow.includes("restore-keys:")&&workflow.includes("fail-on-cache-miss: true"));
ck("unchanged-total-and-native-caps",workflow.includes("    timeout-minutes: 360\n")&&workflow.includes("--timeout 18480 canonical-verification --")&&workflow.includes("        timeout-minutes: 310\n"));
ck("literal60-case-commands",workflow.includes('"$P196_CONTROL/test_compiler_policy_transition.py" --evidence')&&workflow.includes('"$P196_CONTROL/test_current_full.py" --evidence'));
return{workflow,report:{schema:"p196.strong-full-controller-render-result.v1",status:"RENDERED_NO_ACTIVATION",conditions:checks.length,checks,workflow:H.pin(workflow),template:H.pin(templateRaw),binding:R.current_binding,source_candidate:C.candidate,actual_controller:actualController,authority:H.pin(authorityRaw),authorization_fragments:fragments.length,run_blocks:runs.length,run_block_lengths:runs.map(x=>x.length),maximum_run_block_length:Math.max(...runs.map(x=>x.length)),temporal_authority_verified_at_execution:false,actual_provider_event_verified_at_execution:false,activation:null,current_Python:null,current_cache_census:null,current_native:null,qualification:"Deterministic source renderer. Actual gate.render and compiler_policy_transition.authorize remain unchanged and enforce complete binding/DATA, current time, actual push/provider and exact controls before any native work. This renderer creates no authority or reference."}};
};