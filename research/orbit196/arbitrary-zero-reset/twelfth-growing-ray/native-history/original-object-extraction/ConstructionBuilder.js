function buildA0OriginalDataSource(input,U) {
const identity=body=>U.rawIdentity(U.utf8Encode(body,33554432));
let source=input.donor_controller.body;
const journal=[],pool={};
function keep(b){const r=identity(b);pool[r.computed_git_blob]={body:b,record:r};return r;}
function replace(label,before,after,all=false){
 const old=source,positions=[];let p=0;
 while((p=old.indexOf(before,p))!==-1){positions.push(p);p+=before.length;}
 if(!positions.length||(!all&&positions.length!==1))throw Error(label+": "+positions.length+" matches");
 source=all?old.split(before).join(after):old.slice(0,positions[0])+after+old.slice(positions[0]+before.length);
 journal.push({label,before_record:keep(old),after_record:keep(source),positions,old_text:before,new_text:after});
}
function section(label,start,end,next){const a=source.indexOf(start),b=source.indexOf(end,a);if(a<0||b<a)throw Error(label+" anchors");replace(label,source.slice(a,b),next);}
replace("Dedicated A0 module and namespace","OlderHighAdjacentBounds","AZeroTwelfthGrowingRayExclusion",true);
replace("Dedicated controller basename","older_high_data.py","a0_original_data.py",true);
replace("Dedicated class","OlderHighOriginalData","A0Original5971Data",true);
replace("Dedicated helper import namespaces","older_high_data_","a0_original5971_data_",true);
replace("Dedicated original-data schema family","p196-older-high-original-data","p196-a0-original5971-data",true);
replace("Dedicated DATA schema family","p196-older-high-data","p196-a0-original5971-data",true);
replace("Dedicated DATA marker family","OLDER_HIGH_DATA","A0_ORIGINAL5971_DATA",true);
replace("Selected exact specification pin","dc0db8244c75f69925eca7dbc6ccc1b0e8034561",input.spec.record.computed_git_blob);
section("Exact A0 pair, complete primary and finite source specification","def load_spec():","def validate_authorities(",input.new_load_spec);
section("Exact prior Root/peer/context and output custody authority","def validate_authorities(","def root_document(",input.new_validate_authorities);
replace("Inactive A0 DATA activation state","ROOT_BOUND_SINGLE_DATA_ONLY_OLDER_HIGH_EXTRACTION","ROOT_BOUND_SINGLE_DATA_ONLY_A0_5971_EXTRACTION");
replace("Fresh original-primary clearance predicate","FRESH_ORIGINAL_COMPACT_METADATA_CONFIRMED_DATA_INTAKE_UNREQUESTED","FRESH_ORIGINAL_A0_METADATA_CONFIRMED_DATA_INTAKE_UNREQUESTED");
replace("Remove compact-only authority alias",'        self.authority = authorities["compact_authority"]\n',"");
replace("Separate genuine parent custody directory",'"source","parent408","selected"','"source","parentA0","selected"');
replace("Direct primary state replaces virtual compact fields",'        self.creation_record = None\n        self.inner_archive_record = None\n        self.compact_binding_record = None\n','        self.selected_upload_root = None\n        self.parent_inventory_records = {}\n');
section("Direct whole-primary inventory authentication replaces two-level compact reader","    def wrapper_members(self,archive):","    def finish(self,failure):",input.new_primary_methods);
const receiptStart=source.indexOf("        receipt = {",source.indexOf("    def finish(self,failure):"));
const receiptEnd=source.indexOf("        raw = h.json_bytes(receipt)",receiptStart);
replace("Complete DATA-only A0 extraction receipt",source.slice(receiptStart,receiptEnd),input.new_finish_receipt);
replace("Direct primary authentication call","        host.authenticate_reusable177(path)","        host.authenticate_primary(path)");
replace("Transport messages identify original A0 primary","Original compact","Original A0 primary",true);
replace("Transport messages identify original A0 primary lowercase","original compact","original A0 primary",true);
replace("Transport request events identify original primary","ORIGINAL_COMPACT_DATA","ORIGINAL_A0_PRIMARY_DATA",true);
const controller={body:source,record:identity(source)};
const spec=JSON.parse(input.spec.body),oldw=input.donor_workflow.body;
let w=oldw;const wj=[];
function wr(label,before,after){const p=[];let at=0;while((at=w.indexOf(before,at))>=0){p.push(at);at+=before.length;}if(!p.length)throw Error(label);const old=w;w=w.split(before).join(after);wj.push({label,before_record:keep(old),after_record:keep(w),positions:p,old_text:before,new_text:after});}
wr("A0 workflow title","DATA ONLY original admitted OlderHighAdjacentBounds extraction",spec.workflow.name);
wr("A0 workflow job name","Original admitted source and object bytes only",spec.workflow.job_name);
wr("A0 workflow class key","older_high_original_data",spec.workflow.job_key);
wr("A0 workflow path namespace","older-high-original-data","a0-original5971-data");
wr("A0 workflow controller basename","older_high_data.py","a0_original_data.py");
wr("A0 workflow controller identity","2c883b7acc13d7d27006a42bc92b2ef81b60f56b",controller.record.computed_git_blob);
wr("A0 workflow specification identity","dc0db8244c75f69925eca7dbc6ccc1b0e8034561",input.spec.record.computed_git_blob);
const workflow={body:w,record:identity(w)};
const a=JSON.parse(input.donor_inactive.body);
Object.assign(a,{schema:"p196-a0-original5971-data-activation-v1",workflow_name:spec.workflow.name,job_key:spec.workflow.job_key,job_name:spec.workflow.job_name,workflow_path:spec.workflow.active_path,workflow_git_blob:workflow.record.computed_git_blob,spec_git_blob:input.spec.record.computed_git_blob,controller_git_blob:controller.record.computed_git_blob,parent_artifact_id:spec.parent.artifact.id});
const inactiveBody=JSON.stringify(a,null,2)+"\n";const inactive={body:inactiveBody,record:identity(inactiveBody)};
return {schema:"p196-a0-original5971-data-source-construction-v1",controller,workflow,inactive,pool,controller_journal:journal,workflow_journal:wj,actual_reader_invocations:0,native_calls:0,decoder_calls:0,provider_original_requests:0};
}
