"use strict";
const {H}=require("./hash_runtime.cjs");
function assignment(s,name){const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(s);if(!m)throw Error("missing "+name);const start=m.index+m[0].length;const open=s[start];if(open!=="["&&open!=="{")throw Error("bad literal "+name);const close=open==="["?"]":"}";let depth=0,q=false,esc=false;for(let i=start;i<s.length;i++){const c=s[i];if(q){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')q=false;continue;}if(c==='"'){q=true;continue;}if(c===open)depth++;else if(c===close&&--depth===0)return{start,end:i+1,text:s.slice(start,i+1),value:JSON.parse(s.slice(start,i+1))};}throw Error("unclosed "+name);}

function canonical(x){if(x===null||typeof x!=="object")return JSON.stringify(x);if(Array.isArray(x))return"["+x.map(canonical).join(",")+"]";return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";}
function ascii(x){return canonical(x).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function build(input){const frames=[];let out=input.controller;function replace(oldText,newText,label){const first=out.indexOf(oldText);if(first<0||out.indexOf(oldText,first+oldText.length)>=0)throw Error("nonunique frame "+label);frames.push({label,start_utf16:first,old:oldText,new:newText});out=out.slice(0,first)+newText+out.slice(first+oldText.length);}
function constant(name,value){const old=assignment(out,name);replace(out.slice(old.start,old.end),JSON.stringify(value,null,1),"constant/"+name);}
const scope=input.scope,prefix=input.prefix,oldScope=JSON.parse(input.baseline_scope),basePins=assignment(out,"INPUT_PINS").value,newPins=JSON.parse(JSON.stringify(basePins));for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","GIT_ORIGIN_CACHE_MANIFEST.json","ORIGIN_CACHE_BINDING.json","git_origin_cache.py"]){if(!input.files[name])throw Error("missing current data "+name);newPins[name]=H(input.files[name]);}
replace('"""Six remaining low/high return modules over literal139 plus the accepted Task51/high-family pair."""','"""Eight selected actual196 history modules over the unchanged141 accepted providers."""',"current description");
constant("EXPECTED_MODULES",scope.targets.map(t=>t.module));constant("EXPECTED_ENDPOINTS",scope.targets.flatMap(t=>t.endpoints));constant("INPUT_PINS",newPins);
const oldTargetFiles=new Set(oldScope.targets.flatMap(t=>[t.source_path.slice(prefix.length+1),t.audit_path.slice(prefix.length+1),t.original_source_review.local_file]));const newTargetFiles=scope.targets.flatMap(t=>[t.source_path.slice(prefix.length+1),t.audit_path.slice(prefix.length+1),t.original_source_review.local_file]);
for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const oldFiles=assignment(out,name).value;const insertion=oldFiles.findIndex(p=>oldTargetFiles.has(p));if(insertion<0)throw Error("target block missing");const retained=oldFiles.filter(p=>!oldTargetFiles.has(p));const at=oldFiles.slice(0,insertion).filter(p=>!oldTargetFiles.has(p)).length;constant(name,retained.slice(0,at).concat(newTargetFiles,retained.slice(at)));}
const descriptor=H(ascii(scope.targets)).sha256;const oldHash=out.match(/^TARGET_DESCRIPTOR_SHA="([a-f0-9]+)"$/m);replace(oldHash[0],'TARGET_DESCRIPTOR_SHA="'+descriptor+'"',"complete target descriptor");
const pairs=[
['"p196-next-six-low-high-return-fixed-scope-v1"','"p196-next-eight-selected-history-fixed-scope-v1"',"scope schema"],
['"p196-next-six-low-high-return-control-review-v1"','"p196-next-eight-selected-history-control-review-v1"',"control schema"],
['"p196-next-six-low-high-return-project-closure-v1"','"p196-next-eight-selected-history-project-closure-v1"',"project schema"],
['scope["new_module_count"]==6 and scope["new_endpoint_count"]==15','scope["new_module_count"]==8 and scope["new_endpoint_count"]==19',"scope endpoints"],
['scope["old_module_count"]==scope["provider_union_count"]==141 and scope["new_native_stages"]==18','scope["old_module_count"]==scope["provider_union_count"]==141 and scope["new_native_stages"]==24',"scope stages"],
['"BLOCKED: fixed six-module scope is not frozen"','"BLOCKED: fixed eight-module scope is not frozen"',"scope diagnostic"],
['review["new_module_count"]==6 and review["new_endpoint_count"]==15','review["new_module_count"]==8 and review["new_endpoint_count"]==19',"control endpoints"],
['review["old_module_count"]==141 and review["new_native_stages"]==18','review["old_module_count"]==141 and review["new_native_stages"]==24',"control stages"],
['project["old_module_count"]==141 and project["new_module_count"]==6','project["old_module_count"]==141 and project["new_module_count"]==8',"project modules"],
['project["new_endpoint_count"]==15 and project["new_native_stages"]==18','project["new_endpoint_count"]==19 and project["new_native_stages"]==24',"project endpoints and stages"],
['full_inventory["new_module_count"]==6 and full_inventory["new_endpoint_count"]==15','full_inventory["new_module_count"]==8 and full_inventory["new_endpoint_count"]==19',"inventory counts"],
['0<=index<len(EXPECTED_MODULES)==6','0<=index<len(EXPECTED_MODULES)==8',"target ordinal cap"],
['len(self.receipts)==18 and len(self.accepted)==6','len(self.receipts)==24 and len(self.accepted)==8',"accepted result counts"],
['"modules":self.accepted,"endpoint_count":15,"explicit_imported_types":15','"modules":self.accepted,"endpoint_count":19,"explicit_imported_types":19',"accepted endpoint counts"],
['"strict_compilations":6,"official_same_object_replays":6,"native_processes":18','"strict_compilations":8,"official_same_object_replays":8,"native_processes":24',"accepted process counts"]
];for(const [x,y,l]of pairs)replace(x,y,l);
let inverse=out;for(const f of frames.slice().reverse()){if(inverse.slice(f.start_utf16,f.start_utf16+f.new.length)!==f.new)throw Error("inverse location");inverse=inverse.slice(0,f.start_utf16)+f.old+inverse.slice(f.start_utf16+f.new.length);}if(inverse!==input.controller)throw Error("controller inverse");
let workflow=input.workflow;const wfFrames=[];for(const [x,y]of [
["Verify six remaining low and high return modules against 141 restored accepted providers","Verify eight selected actual196 history modules against 141 restored accepted providers"],
["Check six modules, fifteen endpoints and 141 accepted providers","Check eight modules, nineteen endpoints and 141 accepted providers"],
["Six strict compiles, official same-object replays and fifteen full-type imported audits","Eight strict compiles, official same-object replays and nineteen full-type imported audits"]]){const at=workflow.indexOf(x);if(at<0||workflow.indexOf(x,at+x.length)>=0)throw Error("workflow frame");wfFrames.push({start_utf16:at,old:x,new:y});workflow=workflow.slice(0,at)+y+workflow.slice(at+x.length);}
return{controller:out,workflow,controller_frames:frames,workflow_frames:wfFrames,target_descriptor_sha256:descriptor,input_pins:newPins,qualification:"Exact reversal recovers executed352299 controller and workflow; all restoration and stage mechanisms, transport endpoints, resource limits and branch controls remain unchanged."};}
module.exports={build,ascii,assignment};
