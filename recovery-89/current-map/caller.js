return function(H,T,U,inputRaw,staticBodies){
"use strict";
const INPUT={"bytes":7750,"sha256":"4854a75c56b21fe589bc4e0fc8503a8957366385230a11baf44dff5c313568b8","git_blob":"0e3dc205243681ed5a8e27491c7a0112aeaa7d14"};
const MAX=100663296,TOTAL=2147483648,SCHEMA="p196.current-map-measurement.ci.v1";
const need=(ok,label)=>{if(!ok)throw Error("current-measurement-caller: "+label);};
const obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const same=(a,b)=>U.equal(a,b);
const keys=(x,want)=>obj(x)&&same(Object.keys(x).sort(),want.slice().sort());
const sha=x=>typeof x==="string"&&/^[a-f0-9]{40}$/.test(x);
const goodPin=p=>keys(p,["bytes","sha256","git_blob"])&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&p.bytes<=MAX&&sha(p.git_blob)&&/^[a-f0-9]{64}$/.test(p.sha256);
const whole=(raw,p,label)=>{need(typeof raw==="string"&&goodPin(p)&&same(H.pin(raw),p),"Whole "+label);return raw;};
const parsed=(raw,max=MAX)=>{need(typeof raw==="string"&&H.pin(raw).bytes<=max,"Bounded complete JSON");return U.strictJSON(raw,max);};
const canonical=x=>Array.isArray(x)?x.map(canonical):obj(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
const encode=x=>JSON.stringify(canonical(x),null,2)+"\n";
const tuple=(x,label)=>need(keys(x,["commit","tree","files"])&&sha(x.commit)&&sha(x.tree)&&Number.isSafeInteger(x.files)&&x.files>=53,"Exact source tuple "+label);
const relative=p=>{T.validatePath(p);need(!/[\r\n]/.test(p),"No line delimiter in selected path");return p;};
whole(inputRaw,INPUT,"frozen caller INPUT");
const I=parsed(inputRaw);
need(I.schema==="p196.current-map-measurement.caller-input.v1"&&I.repository==="taco-jpg/p196-algorithm"&&I.branch==="organization/physical-reorganization-checkpoint-35","Fixed source-only interface");
need(keys(staticBodies,Object.keys(I.static_files))&&I.static_file_count===21,"All21 complete fixed bodies");
let staticBytes=0;for(const[name,p]of Object.entries(I.static_files)){relative(name);whole(staticBodies[name],p,"static "+name);staticBytes+=p.bytes;}
need(staticBytes===I.static_bytes&&staticBytes===403638,"Exact bounded static byte domain");
const profile=parsed(staticBodies["record-measurement-profile.json"]);
need(Object.keys(profile.source53_pins).length===53&&same(profile.old_limits,{manifest_bytes:MAX,evidence_bytes:TOTAL}),"Literal current53 profile and caps");
const ROOT_FIELDS=["schema","status","source_review","current_inventory_proof","source_installation","source_gate_receipt","origin_source_review","origin_actual_review","origin_case_receipt","plan","source_map","cli_predecessor","current_source","production_encoding_selection","format_grant","map_written","full39_acceptance","native_acceptance","original_endpoint_requests","ref_updates","historical_origin_selection","control_pins"];
function draftCLI(source){
 tuple(source,"CLI finite count");const before=staticBodies["cli-capacity-predecessor.py"],marker=I.CLI_capacity.marker;
 need(before.split(marker).length===2,"One original exact finite capacity literal");
 const replacement="MAX_PATHS = "+source.files+"\n",after=before.replace(marker,replacement),offset=H.utf8(before.slice(0,before.indexOf(marker))).length;
 need(after.replace(replacement,marker)===before,"Complete finite capacity inverse");
 return{schema:SCHEMA+".finite-CLI-capacity",before:H.pin(before),after:H.pin(after),before_utf8:before,after_utf8:after,
  span:{utf8_offset:offset,before:marker,after:replacement},original:146904,selected:source.files,all_other_bytes_literal:true,
  byte_caps_unchanged:true,source_selection:null,encoding_selection:null,format_grant:null};
}
function counterRecord(raw,metadataRaw){
 const c=parsed(raw);need(keys(c,["schema","issuer","status","repository","branch","workflow_path","ci_base","prior_run_number","expected_run_number","expected_attempt","observation_kind","metadata"]),"Exact external counter fields");
 need(c.schema===SCHEMA+".counter-observation"&&c.issuer==="/root"&&c.status==="ROOT_OBSERVED_PROSPECTIVE_WORKFLOW_COUNTER"&&c.repository===I.repository&&c.branch===I.branch&&c.workflow_path===I.workflow_path,"Genuine external workflow observation record");
 tuple(c.ci_base,"counter CI");need(Number.isSafeInteger(c.prior_run_number)&&c.prior_run_number>=0&&Number.isSafeInteger(c.expected_run_number)&&c.expected_run_number===c.prior_run_number+1&&c.expected_attempt===1,"Exact prospective next counter and first attempt");
 need(c.observation_kind===(c.prior_run_number===0?"SPECIFIC_WORKFLOW_NOT_FOUND":"COMPLETE_SELECTED_WORKFLOW_RUNS"),"Disclosed counter observation type");
 whole(metadataRaw,c.metadata,"complete workflow observation");return c;
}
function prepareValue(args){
 need(keys(args,["measurementRootRaw","measurementRootPin","planRaw","sourceMapRaw","controlBodies","authorityBodies","sourceReviewRaw","counterRaw","workflowMetadataRaw"]),"Exact complete current-input interface");
 whole(args.measurementRootRaw,args.measurementRootPin,"external current measurement Root");
 const mr=parsed(args.measurementRootRaw),plan=parsed(args.planRaw),sm=parsed(args.sourceMapRaw);
 need(keys(mr,ROOT_FIELDS)&&mr.schema==="p196.public-map.current-record-measurement.v1.Root"&&mr.status==="ROOT_SELECTED_READ_ONLY_CURRENT_MEASUREMENT","Exact explicit current read-only Root");
 tuple(mr.current_source,"current measurement");const source=mr.current_source;
 for(const role of ["source_review","current_inventory_proof","source_installation","source_gate_receipt","origin_source_review","origin_actual_review","origin_case_receipt","plan","source_map","cli_predecessor"])need(goodPin(mr[role]),"Whole selected authority "+role);
 whole(args.planRaw,mr.plan,"current complete plan");whole(args.sourceMapRaw,mr.source_map,"current complete53 map");
 need(plan.schema==="p196.public-manifest-binding-cli.v1.plan"&&plan.repository===I.repository&&plan.remote_writes===false&&plan.native_commands===false&&plan.private_controllers===false,"Original public plan scope");
 need(same(plan.target,{commit:source.commit,tree:source.tree})&&same(sm.source,plan.target)&&plan.context.target_commit===source.commit,"One current source across plan and source53");
 need(sm.schema==="p196.public-manifest-current-source-map.v2"&&sm.source_pin_count===53&&same(sm.source_pins,profile.source53_pins)&&same(plan.source_pins,profile.source53_pins),"All53 literal current source identities");
 need(same(plan.limits,{manifest_bytes:MAX,tracked_paths:source.files,evidence_bytes:TOTAL}),"Original byte caps and selected finite path count");
 need((plan.context.row_format_selection??null)===null&&(plan.context.record_encoding_selection??null)===null&&mr.production_encoding_selection===null&&mr.format_grant===null&&mr.map_written===false&&mr.full39_acceptance===false&&mr.native_acceptance===false&&mr.original_endpoint_requests===0&&mr.ref_updates===0,"No encoding/format/map/native/endpoint authority");
 const origin=plan.context.historical_origin_selection;
 need(obj(origin)&&same(origin.source,source)&&same(origin.helper,profile.source53_pins["tools/historical_origins.py"])&&same(mr.historical_origin_selection,origin),"New actual measured-origin selection on this same complete source");
 need(obj(plan.control_pins)&&same(mr.control_pins,plan.control_pins),"Every complete Root-selected control pin");
 const files={},raws={},add=(name,raw,expected,role)=>{relative(name);whole(raw,expected,name);if(Object.hasOwn(files,name)){need(same(files[name].identity,expected)&&raws[name]===raw,"No incompatible file collision "+name);return;}files[name]={mode:"100644",identity:expected,source_role:role};raws[name]=raw;};
 for(const[name,p]of Object.entries(I.static_files))add(name,staticBodies[name],p,"static/"+name);
 for(const name of I.required_static_plan_controls)need(same(plan.control_pins[name],I.static_files[name]),"Literal selected measurement control "+name);
 const required={};
 function requireBody(name,p){relative(name);need(goodPin(p),"Complete required body pin");if(required[name])need(same(required[name],p),"Consistent repeated descriptor");else required[name]=p;}
 for(const[name,p]of Object.entries(plan.control_pins))requireBody(name,p);
 function descriptor(d){need(obj(d)&&typeof d.file==="string"&&goodPin(d.identity)&&(d.mode??"100644")==="100644","Complete ordinary input descriptor");requireBody(d.file,d.identity);}
 need(keys(plan.fixtures,["stale_rows","baseline_observations","relocations","prior_additions"]),"All four original fixture inputs");
 for(const d of Object.values(plan.fixtures))descriptor(d);
 need(Array.isArray(plan.extensions),"Complete ordered selected extensions");for(const d of plan.extensions)descriptor(d);
 need(obj(origin.inputs)&&Object.keys(origin.inputs).length>0,"Complete separately selected native-origin roles");for(const d of Object.values(origin.inputs))descriptor(d);
 const missing=Object.keys(required).filter(name=>!Object.hasOwn(I.static_files,name));
 need(keys(args.controlBodies,missing),"Every complete dynamic control, fixture, extension and origin role; no extras");
 for(const[name,p]of Object.entries(required))add(name,Object.hasOwn(I.static_files,name)?staticBodies[name]:args.controlBodies[name],p,Object.hasOwn(I.static_files,name)?"static/"+name:"control/"+name);
 const cli=draftCLI(source);need(raws["public_manifest_binding_cli.py"]===cli.after_utf8&&same(plan.control_pins["public_manifest_binding_cli.py"],cli.after),"Exact finite CLI derivative and complete inverse");
 for(const[name,role]of [["public_manifest_rebind_core.py","core"],["public_historical_origin_insertion.py","validator"],["public_manifest_record_encoding.py","splicer"]])need(same(plan.control_pins[name],profile[role]),"Approved current53 operative dependency "+role);
 need(same(mr.cli_predecessor,profile.cli_predecessor)&&same(mr.source_gate_receipt,profile.source_gate_receipt)&&same(profile.source_gate_receipt,I.static_files["accepted-source-cases.json"]),"Actual454 and literal CLI antecedent");
 need(keys(args.authorityBodies,I.external_authority_roles),"All six exact current source/origin authorities");
 for(const role of I.external_authority_roles)add("authority/"+role+".json",args.authorityBodies[role],mr[role],"authority/"+role);
 const review=parsed(args.sourceReviewRaw),counter=counterRecord(args.counterRaw,args.workflowMetadataRaw);
 need(review.schema===SCHEMA+".source-review"&&review.status==="PASS_SOURCE_ONLY"&&same(review.source_input,INPUT)&&review.native_acceptance===false&&review.original_endpoint_requests===0,"Separate exact independent CI-source review");
 const commits=new Set();
 for(const role of ["baseline","inspected","target"]){need(obj(plan[role])&&sha(plan[role].commit)&&sha(plan[role].tree),"Complete local Git endpoint "+role);commits.add(plan[role].commit);}
 for(const d of plan.extensions){const stage=parsed(raws[d.file]);need(stage.schema==="p196.public-manifest-binding-cli.v1.extension"&&stage.selection_status==="ROOT_SELECTED_PUBLIC_PHYSICAL_TRANSITION"&&stage.physical_adoption!==null&&stage.physical_adoption!==undefined,"Only explicitly adopted complete extension");
  for(const role of ["source","target"]){need(obj(stage[role])&&sha(stage[role].commit)&&sha(stage[role].tree),"Exact immutable extension endpoint");commits.add(stage[role].commit);}}
 const external={"measurement-Root.json":[args.measurementRootRaw,args.measurementRootPin,"measurementRootRaw"],"public_binding_plan.json":[args.planRaw,mr.plan,"planRaw"],"current_source_map.json":[args.sourceMapRaw,mr.source_map,"sourceMapRaw"],"CI_SOURCE_REVIEW.json":[args.sourceReviewRaw,H.pin(args.sourceReviewRaw),"sourceReviewRaw"],"CI_COUNTER_OBSERVATION.json":[args.counterRaw,H.pin(args.counterRaw),"counterRaw"],"CI_WORKFLOW_METADATA.json":[args.workflowMetadataRaw,H.pin(args.workflowMetadataRaw),"workflowMetadataRaw"]};
 for(const[name,[raw,p,role]]of Object.entries(external)){need(!Object.hasOwn(files,name),"Reserved exact external filename "+name);add(name,raw,p,"input/"+role);}
 const commands=[{stage:"current-measurement-entry32",argv:["python3","-I","-B","<public-controls>/test_current_measurement_entry.py","--out","<external-evidence>/entry32.json"],critical:true},
  {stage:"measure-complete-current-map",argv:["python3","-I","-B","<public-controls>/run_current_measurement.py","--repo",".","--controls","<public-controls>","--Root-sha256",args.measurementRootPin.sha256,"--out","<external-evidence>/measurement"],critical:true}];
 const controlPins={...plan.control_pins};for(const name of ["measurement-Root.json","public_binding_plan.json","current_source_map.json"])controlPins[name]=files[name].identity;
 const configuration={schema:"p196.public.repository-maintenance.v1.config",repository:I.repository,mode:"inspect",remote_writes:false,target:plan.target,source_pins:plan.source_pins,control_pins:controlPins,commands};
 const configurationRaw=encode(configuration);need(!Object.hasOwn(files,"configuration.json"),"Separate controller filename is absent");add("configuration.json",configurationRaw,H.pin(configurationRaw),"derived/configuration.json");files["configuration.json"].utf8=configurationRaw;
 const sourceBytes=Object.values(plan.source_pins).reduce((n,p)=>{need(goodPin(p),"Every complete source pin");return n+p.bytes;},0);
 const preparedBytes=Object.values(files).reduce((n,f)=>n+f.identity.bytes,0);
 need(Object.keys(files).length+1<=I.limits.complete_control_files&&sourceBytes+preparedBytes<=TOTAL,"Source53 plus every role/fixture under unchanged aggregate before final Root");
 return{schema:SCHEMA+".prepared",status:"PREPARED_SOURCE_ONLY_EXTERNAL_CI_ROOT_REQUIRED",input:INPUT,
  measurement_Root:args.measurementRootPin,plan:mr.plan,source_map:mr.source_map,current_source:source,
  source_review:H.pin(args.sourceReviewRaw),counter_observation:H.pin(args.counterRaw),counter,
  required_git_commits:[...commits].sort(),files,file_pins:Object.fromEntries(Object.entries(files).map(([n,f])=>[n,f.identity])),
  complete_prepared_file_count:Object.keys(files).length,complete_prepared_bytes:preparedBytes,source53_bytes:sourceBytes,
  configuration:H.pin(configurationRaw),commands,cli_capacity_pair:cli,
  original39_and_seven_commands_changed:false,production_encoding_selection:null,format_grant:null,full39_acceptance:false,native_acceptance:false,original_endpoint_requests:0,ref_updates:0};
}
function render(args,preparedRaw,preparedPin,RootRaw,RootPin,basisRaw,basisPin){
 whole(preparedRaw,preparedPin,"complete previously prepared current files");
 const prepared=prepareValue(args);
 need(encode(prepared)===preparedRaw,"Byte-identical complete current preparation");
 whole(RootRaw,RootPin,"externally issued genuine CI Root");
 whole(basisRaw,basisPin,"complete current native CI basis");
 need(basisPin.bytes<=I.limits.ci_basis_bytes,"Bounded complete CI basis");
 const basis=parsed(basisRaw,I.limits.ci_basis_bytes);
 need(keys(basis,["commit","tree","files","rows"]),"Complete typed CI basis fields");
 const base={commit:basis.commit,tree:basis.tree,files:basis.files};tuple(base,"complete CI basis");
 need(obj(basis.rows)&&Object.keys(basis.rows).length===base.files,"Complete CI leaf cardinality");
 const before=T.build(basis.rows);need(before.ids[""]===base.tree&&before.files===base.files,"Full actual native CI tree reconstruction");
 need(same(prepared.counter.ci_base,base),"Counter observation selects this same complete current CI basis");
 const expectedRoot={schema:SCHEMA+".Root",issuer:"/root",status:"ROOT_SELECTED_READ_ONLY_CURRENT_MEASUREMENT_CI",
  repository:I.repository,branch:I.branch,workflow_path:I.workflow_path,workflow_name:I.workflow_name,
  ci_base:base,current_source:prepared.current_source,expected_parents:[base.commit,prepared.current_source.commit],
  expected_run_number:prepared.counter.expected_run_number,expected_attempt:1,
  prepared_files:prepared.file_pins,measurement_Root:prepared.measurement_Root,plan:prepared.plan,source_map:prepared.source_map,
  required_git_commits:prepared.required_git_commits,caller_source_input:INPUT,
  source_review:prepared.source_review,counter_observation:prepared.counter_observation,
  production_encoding_selection:null,format_grant:null,full39_acceptance:false,native_acceptance:false,
  original_endpoint_requests:0,ref_updates:0};
 const Root=parsed(RootRaw);need(same(Root,expectedRoot),"All external genuine Root fields match complete prepared inputs");
 need(base.commit!==prepared.current_source.commit,"Distinct exact CI and source parents");
 const prefix=I.package_directory;
 need(!Object.keys(basis.rows).some(p=>p===prefix||p.startsWith(prefix+"/"))&&!Object.hasOwn(basis.rows,I.workflow_path),"Complete new package and workflow path absence");
 const manifest={schema:SCHEMA+".manifest",files:{...prepared.file_pins,"CI_ROOT.json":RootPin}};
 need(!Object.hasOwn(prepared.files,"CI_ROOT.json")&&!Object.hasOwn(prepared.files,"manifest.json"),"Reserved final Root and manifest paths absent");
 const manifestRaw=encode(manifest),manifestPin=H.pin(manifestRaw);
 need(goodPin(manifestPin)&&Object.keys(manifest.files).length<=I.limits.complete_control_files,"Unchanged complete manifest bounds");
 const allInputBytes=prepared.source53_bytes+prepared.complete_prepared_bytes+RootPin.bytes+manifestPin.bytes;
 need(allInputBytes<=TOTAL,"Complete source53 controls fixtures and final Root under unchanged aggregate");
 let workflow=staticBodies["workflow-template.yml"];
 const substitutions={"__CURRENT_SOURCE_COMMIT__":prepared.current_source.commit,"__MANIFEST_SHA256__":manifestPin.sha256,"__WRAPPER_SHA256__":I.static_files["measurement_ci.py"].sha256};
 for(const[marker,value]of Object.entries(substitutions)){
  need(workflow.includes(marker)&&/^[a-f0-9]+$/.test(value),"Exact finite workflow substitution");
  workflow=workflow.split(marker).join(value);
 }
 need(!/__CURRENT_|__MANIFEST_|__WRAPPER_/.test(workflow),"No unresolved workflow source selectors");
 const workflowPin=H.pin(workflow);need(workflowPin.bytes<I.limits.workflow_bytes_exclusive,"GitHub workflow UTF8 below500000 bytes");
 const files={};
 for(const[name,d]of Object.entries(prepared.files))files[prefix+"/"+name]={...d};
 files[prefix+"/CI_ROOT.json"]={mode:"100644",identity:RootPin,source_role:"external/CI_ROOT.json",utf8:RootRaw};
 files[prefix+"/manifest.json"]={mode:"100644",identity:manifestPin,source_role:"derived/manifest.json",utf8:manifestRaw};
 files[I.workflow_path]={mode:"100644",identity:workflowPin,source_role:"derived/workflow.yml",utf8:workflow};
 const operations=Object.keys(files).sort().map(path=>({kind:"A",path,before:null,after:{mode:"100644",type:"blob",git_blob:files[path].identity.git_blob,bytes:files[path].identity.bytes}}));
 for(const op of operations)need(!Object.hasOwn(basis.rows,op.path),"Every new destination is absent");
 const afterRows=T.apply(basis.rows,operations),after=T.build(afterRows);
 const inverseRows=T.apply(afterRows,operations,true),inverse=T.build(inverseRows);
 need(same(inverseRows,basis.rows)&&inverse.ids[""]===base.tree,"Complete literal-T additions forward and inverse");
 need(after.files===base.files+operations.length,"Exact additive native cardinality");
 for(const[path,row]of Object.entries(basis.rows))need(same(afterRows[path],row),"Every previous CI leaf including39/seven controls literal");
 const paths=Object.keys(after.providers).filter(path=>before.ids[path]!==after.ids[path]).sort((a,b)=>b.split("/").length-a.split("/").length||(a<b?-1:a>b?1:0));
 const frames=paths.map(path=>({path,before:before.providers[path]??null,after:after.providers[path]}));
 need(frames.some(f=>f.path==="")&&frames.every(f=>T.treeId(f.after.tree)===f.after.sha),"Complete changed native provider identities");
 const totalControlBytes=Object.values(files).reduce((n,d)=>n+d.identity.bytes,0);
 return encode({schema:SCHEMA+".render",status:"RENDERED_ADDITIONS_FOR_EXTERNAL_ROOT_INSTALLATION",
  input:INPUT,prepared:preparedPin,Root:RootPin,complete_CI_basis:basisPin,source_review:prepared.source_review,
  counter_observation:prepared.counter_observation,base,source:prepared.current_source,
  expected_parents:Root.expected_parents,target:{tree:after.ids[""],files:after.files},
  operations,files,native_directories:frames,manifest:manifestPin,workflow:workflowPin,
  counters:{added_files:operations.length,modified_files:0,deleted_files:0,literal_prior_files:base.files,
    complete_changed_directories:frames.length,complete_control_bytes:totalControlBytes,
    complete_selected_input_bytes:allInputBytes,source53_files:53,source53_bytes:prepared.source53_bytes},
  complete_inverse:{restored_tree:inverse.ids[""],restored_files:inverse.files,all_prior_rows_literal:true},
  execution:{expected_run_number:Root.expected_run_number,expected_attempt:1,actual_run:null,
    wrapper32:"PENDING_CURRENT_CI",entry32:"PENDING_CURRENT_CI",measurement:"PENDING_CURRENT_CI",
    original39_and_seven_commands_changed:false,prior454:"EXACT_LINKED_SOURCE_ACCEPTANCE_ONLY",source152:"EXACT_LINKED_SOURCE_ACCEPTANCE_ONLY"},
  production_encoding_selection:null,format_grant:null,full39_acceptance:false,native_acceptance:false,
  original_endpoint_requests:0,ref_updates:0,
  qualification:"The supplied Root alone selects exact current source/origin bodies and the prospective counter. This inert constructor performs no request, commit, ref mutation, current measurement, map write or production acceptance."});
}
function inspect(){return encode({schema:SCHEMA+".source-inspection",input:INPUT,
 static_files:I.static_files,static_file_count:I.static_file_count,static_bytes:I.static_bytes,
 profile:I.profile,runtime_limits:I.runtime_limits,limits:I.limits,external_authority_roles:I.external_authority_roles,
 case_domains:I.case_domains,current_source:null,genuine_measurement_Root:null,genuine_CI_Root:null,
 production_encoding_selection:null,format_grant:null,full39_acceptance:false,native_acceptance:false,original_endpoint_requests:0,ref_updates:0});}
return{inspect,draftCLI,prepare:args=>encode(prepareValue(args)),render};
};
