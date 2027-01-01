return function(H,rawByRole,genuineRootInputRaw,expectedGenuineRootInputPin,mode="render"){
const pins={"configuration":{"bytes":12569,"sha256":"366e4635aaeb5f1f1a60febf292f4b6d28f21a86946aea4ad821c9c367a8b368","git_blob":"cebd73aafd7500d5137699a90e1f2fa1942fb42e"},"adapter":{"bytes":42473,"sha256":"af28d23f011f6b599b3395c82e2f9861a62071546b364bc5b648120c7d6b6475","git_blob":"22ceab4da49d12a4d00b16c896074533c8bc933e"},"tests":{"bytes":25043,"sha256":"dc9774d89940ebc0066178b3ff07252c7e42f0262b23c4660157b020b2bae167","git_blob":"9bb5258c061b496f5dac033eed6d51b802a530d2"},"workflow_template":{"bytes":9194,"sha256":"8e9dee2ce8876ae8e8489f41868518fe5d499dcc71fae7612dce730aaafe43d2","git_blob":"2dc133de8d9ae83898e4c9a9eeab6dff6d6c5daa"}};
const need=(v,m)=>{if(!v)throw Error(m);};
const same=(a,b)=>{
 if(a===null||b===null)return a===b;
 if(typeof a!==typeof b)return false;
 if(typeof a!=="object")return a===b;
 if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));
 const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();
 return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&same(a[k],b[k]));
};
const hex=(x,n)=>typeof x==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(x);
const identity=p=>p&&typeof p==="object"&&!Array.isArray(p)&&same(Object.keys(p).sort(),["bytes","git_blob","sha256"])
 &&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&p.bytes<=2147483648&&hex(p.git_blob,40)&&hex(p.sha256,64);
function strictRoot(text){
 let at=0;const ws=()=>{while(/[ \t\r\n]/.test(text[at]||"\0"))at++;};
 function value(){
  ws();const c=text[at];
  if(c==='"'){let start=at++;for(;at<text.length;at++){if(text[at]==="\\"){at++;continue;}if(text[at]==='"'){at++;return JSON.parse(text.slice(start,at));}}throw Error("ROOT_STRING");}
  if(c==="{"){at++;const out={},keys=new Set();ws();if(text[at]==="}"){at++;return out;}while(true){ws();need(text[at]==='"',"ROOT_KEY");const k=value();need(!keys.has(k),"ROOT_DUPLICATE_KEY");keys.add(k);ws();need(text[at++]===":","ROOT_COLON");Object.defineProperty(out,k,{value:value(),enumerable:true,configurable:true,writable:true});ws();const end=text[at++];if(end==="}")return out;need(end===",","ROOT_OBJECT");}}
  if(c==="["){at++;const out=[];ws();if(text[at]==="]"){at++;return out;}while(true){out.push(value());ws();const end=text[at++];if(end==="]")return out;need(end===",","ROOT_ARRAY");}}
  for(const [token,v]of [["true",true],["false",false],["null",null]])if(text.slice(at,at+token.length)===token){at+=token.length;return v;}
  const match=text.slice(at).match(/^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/);
  need(match&&/^(?:0|[1-9][0-9]*)$/.test(match[0]),"ROOT_CANONICAL_NONNEGATIVE_INTEGER");
  const v=Number(match[0]);need(Number.isSafeInteger(v),"ROOT_SAFE_INTEGER");at+=match[0].length;return v;
 }
 need(typeof text==="string","ROOT_TEXT");const out=value();ws();need(at===text.length,"ROOT_TRAILING");return out;
}
const expectedFiles={"resume_retained.py":pins.adapter,"test_resume_retained.py":pins.tests,"configuration.json":pins.configuration};
const iface={schema:"p196.retained-format-custody.renderer-interface.v1",source_pins:pins,local_files:expectedFiles,
 required_Root_INPUT_schema:"p196.retained-format-custody.Root-INPUT.v1",
 required_Root_status:"ROOT_AUTHORIZED_SINGLE_RETAINED_DERIVATIVE_RESUME",
 required_Root_top_level_fields:["schema","status","configuration","files","latest_derivative","historical_failure","not_before","expires","activation","latest_derivative_ZIP_requests","original_inspection_ZIP_requests","original_LOG_requests","whole_original_zip_create_requests","automatic_retry","ref_updates","native_acceptance","formatting_authority"],
 required_activation_fields:["ref","workflow_path","workflow_name","job","actor","actor_id","parent"],
 installation_directory:".github/public-p196-retained-custody-resume",
 workflow_path:".github/workflows/resume-public-p196-retained-format-custody.yml",
 selectable_derivative_artifact:18392645195,latest_derivative_ZIP_requests:1,
 original_inspection_artifact:18390681241,original_inspection_ZIP_requests:0,original_LOG_requests:0,
 whole_original_zip_create_requests:0,old_uncertain_write_retried:false,automatic_retry:false,
 conservative_post_upper_bound:607,max_blob_writes:768,raw_part_bytes:786432,
 prior_cases:32,new_cases:24,total_current_cases:56,Root_authorization:null,Root_closed_custody_acknowledgment:null,
 Root_formatting_authority:null,native_acceptance:false,ref_updates:0,
 qualification:"Inert source renderer. Only a separately pinned genuine Root INPUT may select the latest retained derivative and current parent lease. Original inspection endpoints and the uncertain whole ZIP CREATE remain excluded."};
if(mode==="interface")return JSON.stringify(iface,null,2)+"\n";
need(mode==="render","EXACT_MODE");
need(rawByRole&&same(Object.keys(rawByRole).sort(),Object.keys(pins).sort()),"FOUR_WHOLE_SOURCE_ROLES");
for(const role of Object.keys(pins))need(typeof rawByRole[role]==="string"&&same(H.pin(rawByRole[role]),pins[role]),"WHOLE_SOURCE_"+role);
need(typeof genuineRootInputRaw==="string"&&identity(expectedGenuineRootInputPin)
 &&same(H.pin(genuineRootInputRaw),expectedGenuineRootInputPin),"GENUINE_SEPARATELY_PINNED_ROOT_INPUT");
const cfg=JSON.parse(rawByRole.configuration),r=strictRoot(genuineRootInputRaw);
need(r&&same(Object.keys(r).sort(),iface.required_Root_top_level_fields.slice().sort())
 &&r.schema===iface.required_Root_INPUT_schema&&r.status===iface.required_Root_status
 &&same(r.configuration,pins.configuration)&&same(r.files,expectedFiles)
 &&same(r.latest_derivative,cfg.latest_derivative)&&same(r.historical_failure,cfg.historical_failure)
 &&r.latest_derivative_ZIP_requests===1&&r.original_inspection_ZIP_requests===0&&r.original_LOG_requests===0
 &&r.whole_original_zip_create_requests===0&&r.automatic_retry===false&&r.ref_updates===0
 &&r.native_acceptance===false&&r.formatting_authority===null,"EXACT_DERIVATIVE_ONLY_ROOT_SCOPE");
const a=r.activation;
need(a&&same(Object.keys(a).sort(),iface.required_activation_fields.slice().sort())
 &&a.parent&&same(Object.keys(a.parent).sort(),["commit","tree"])&&hex(a.parent.commit,40)&&hex(a.parent.tree,40)
 &&a.ref===cfg.branch&&a.workflow_path===cfg.workflow_path&&a.workflow_name===cfg.workflow&&a.job===cfg.job
 &&typeof a.actor==="string"&&a.actor.length>0&&a.actor.length<=100&&!/[\x00-\x20\x7f]/.test(a.actor)
 &&typeof a.actor_id==="string"&&/^[1-9][0-9]{0,19}$/.test(a.actor_id),"EXACT_CURRENT_PARENT_ACTOR_EVENT");
const stamp=x=>{need(typeof x==="string"&&/^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$/.test(x),"CANONICAL_LEASE");
 const t=Date.parse(x);need(Number.isFinite(t)&&new Date(t).toISOString().replace(".000Z","Z")===x,"EXACT_TIME");return t;};
const begin=stamp(r.not_before),end=stamp(r.expires);
need(end>begin&&end-begin<=28800000,"FINITE_LEASE_RUNTIME_RECHECK_REQUIRED");
need(cfg.Root_INPUT===null&&cfg.Root_formatting_authority===null&&cfg.production_DATA===null
 &&cfg.current_owner_admission===null&&cfg.native_acceptance===false&&cfg.ref_updates===0,"INERT_PROFILE");
let workflow=rawByRole.workflow_template;
need(workflow.split("__ROOT_INPUT_PIN_JSON__").length===3,"TWO_ROOT_PIN_SUBSTITUTIONS");
workflow=workflow.split("__ROOT_INPUT_PIN_JSON__").join(JSON.stringify(expectedGenuineRootInputPin));
const dir=iface.installation_directory;
const files={
 [dir+"/configuration.json"]:rawByRole.configuration,
 [dir+"/resume_retained.py"]:rawByRole.adapter,
 [dir+"/test_resume_retained.py"]:rawByRole.tests,
 [dir+"/Root-INPUT.json"]:genuineRootInputRaw,
 [iface.workflow_path]:workflow
};
const rows=Object.keys(files).sort().map(path=>{const p=H.pin(files[path]);return {operation:"A",path,before:null,after:{mode:"100644",type:"blob",git_blob:p.git_blob,bytes:p.bytes},identity:p};});
return JSON.stringify({schema:"p196.retained-format-custody.rendered-source.v1",
 status:"PREPARED_EXACT_ROOT_RETAINED_DERIVATIVE_RESUME",parent:a.parent,source_pins:pins,
 genuine_Root_INPUT:expectedGenuineRootInputPin,files,operations:rows,
 latest_derivative:cfg.latest_derivative,derivative_acquisition_executed:false,
 old_uncertain_write_retried:false,original_inspection_ZIP_requests:0,
 prior_cases:32,new_cases:24,actual_case_results:null,actual_archive_custody:null,
 Root_closed_custody_acknowledgment:null,Root_formatting_authority:null,native_acceptance:false,ref_updates:0},null,2)+"\n";
};