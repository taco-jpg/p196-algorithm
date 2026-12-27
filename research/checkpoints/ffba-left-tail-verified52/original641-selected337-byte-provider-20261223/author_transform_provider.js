function transform337(source,specSha){
let out=source;const stages=[];
function change(label,before,after,count=null){
 let positions=[],i=0;while((i=out.indexOf(before,i))!==-1){positions.push(i);i+=before.length;}
 if(!positions.length||(count!==null&&positions.length!==count))throw Error(label+": unexpected occurrence count "+positions.length);
 const old=out;let cursor=0,newText="",offsets=[];
 for(const at of positions){newText+=old.slice(cursor,at);offsets.push(newText.length);newText+=after;cursor=at+before.length;}out=newText+old.slice(cursor);
 stages.push({label,before,after,old_offsets:positions,new_offsets:offsets,count:positions.length});
}
function token(label,before,after){
 const re=new RegExp("\\b"+before+"\\b","g"), positions=[...out.matchAll(re)].map(m=>m.index);
 if(!positions.length)throw Error(label+": no tokens");
 const old=out;let cursor=0,newText="",offsets=[];for(const at of positions){newText+=old.slice(cursor,at);offsets.push(newText.length);newText+=after;cursor=at+before.length;}out=newText+old.slice(cursor);
 stages.push({label,before,after,old_offsets:positions,new_offsets:offsets,count:positions.length,whole_token:true});
}
change("current original label","original640","original641");
change("current uppercase label","ORIGINAL640","ORIGINAL641");
change("current archive basename","Original640","Original641");
change("historical retained provider label","original639","original640");
change("copy dispatcher and filenames","copy640","copy641");
change("current selected manifest label","selected333","selected337");
change("prior selected manifest label","selected321","selected333");
change("current uppercase selection label","SELECTED333","SELECTED337");
change("prior uppercase selection label","SELECTED321","SELECTED333");
change("current core field","core667","core671");
for(const [a,b]of [["333","337"],["321","333"],["666","674"],["667","671"],["655","667"],["668","672"],["656","668"],["38","26"],["235","171"],["12","4"],["13","5"],["25","21"]])token("scope token "+a,a,b);
change("artifact identifier","17957729184","17961227578",1);
change("artifact exact bytes","1065866479","1094801889",1);
change("artifact exact digest","9400332fb24cf709c378a609efc9f041fbe07c0d30e0adb0f119ef8919b5df4d","abfd57b79a2ee1edeee0964c3543dd78cab4c7981e84049816ddd5ba8fd5492c",1);
change("current core digest","9cdf11268859e344fa99f6e7b89cf9012d6b236307306a8f8a74ee5a3f96f4a9","75ba73e9e153f2c86188a939b0164176ab3f7bf11fea79c248dacfa1e22354de",1);
change("current specification digest","2ce3a2e806edcb998b708a033283b4f9394b7883b614b63cc82ad4cfd04b57d0",specSha,1);
change("selected proof byte total","251339271","261115540",1);
change("selected total bytes","811755849","821532118",1);
change("prior selected proof bytes","237176409","251339271",2);
change("original run identifier","52065174363","52072994172");
change("original job identifier","160987018538","161011863026",1);
change("original head","1a27fa7da6fbe3853f82cd62211394c3529b2f33","4a652026f953799192564753fa13e9c61390c837",1);
change("actual new proof root","p196_native640_even_opening_remaining","p196_native641_six_zero_leading_remaining");
change("actual prior/runtime root","p196_native640_original640_copy321","p196_native641_original640_copy333");
change("two retained proof roots",
 'MAIN_ROOT = "p196_native641_six_zero_leading_remaining/lean"',
 'MAIN_ROOT = "p196_native641_six_zero_leading_remaining/lean"\nPRIOR_ROOT = "p196_native641_original640_copy333/lean"',1);
change("projection filename","original641_acceptance.json","original641_acceptance_projection.json");
change("projection accepted status","ACCEPTED_EXACT_FIRST_TWELVE_ORIGINAL_MODULES_ONLY","ACCEPTED_EXACT_FIRST_FOUR_ORIGINAL_MODULES_ONLY",1);
change("twelve tuple diagnostic","Exact twelve appended tuples","Exact four appended tuples",1);
change("single artifact wrapper",
 'require(isinstance(retained, dict) and set(retained) == {"artifacts"} and\n            isinstance(retained["artifacts"], list) and len(retained["artifacts"]) == 1,\n            "Exact original641 single-artifact wrapper")\n    artifact = retained["artifacts"][0]',
 'require(isinstance(retained, list) and len(retained) == 1,\n            "Exact original641 published single-artifact array")\n    artifact = retained[0]',1);
change("actual original26 label","Original38 plan scope","Original26 plan scope",1);
change("prior provider count diagnostics","Exact original641 single prior-provider catalog","Exact original641 single prior-provider catalog",1);
change("selected prior plan diagnostic","Executed selected333 plan binding","Executed selected333 plan binding",1);
change("prior metadata diagnostic","Unchanged merged prior321 metadata","Unchanged prior333 metadata",1);
change("failed prefix diagnostic","Preserved failed thirteenth target and25 unattempted targets","Preserved failed fifth target and21 unattempted targets",1);
change("fixed selected coverage diagnostic","Exact333 byte coverage","Exact337 byte coverage",1);
change("opened specification limit",'spec["opened_member_body_limit"] == 671','spec["opened_member_body_limit"] == 675',1);
change("opened copier limit",'receipt["opened_archive_member_bodies"] <= 671','receipt["opened_archive_member_bodies"] <= 675',1);
change("resolved suffix count",'len(resolved) == 671','len(resolved) == 675',1);
change("opened success total",'receipt["opened_archive_member_bodies"] == 671','receipt["opened_archive_member_bodies"] == 675',1);
change("current provenance root gate",
 'MAIN_ROOT == plan["paths"]["new_target_work_child"] + "/lean",',
 'MAIN_ROOT == plan["paths"]["new_target_work_child"] + "/lean" and\n            PRIOR_ROOT == plan["paths"]["provider_work_children"]["original640"] + "/lean",',1);
change("selected row root assignment",
 'if module in new_targets:\n            origin, original_plan = new_targets[module], original_plans[module]',
 'row_root = MAIN_ROOT if module in new_targets else PRIOR_ROOT\n        if module in new_targets:\n            origin, original_plan = new_targets[module], original_plans[module]',1);
change("row location",
 'require(row["original_location"] == MAIN_ROOT and',
 'require(row["original_location"] == row_root and',1);
change("member row suffixes",
 'expected["archive_suffix"] == MAIN_ROOT + "/" + relative and\n                    expected["original_absolute_path"] ==\n                    ORIGINAL_WORK_PREFIX + MAIN_ROOT + "/" + relative,',
 'expected["archive_suffix"] == row_root + "/" + relative and\n                    expected["original_absolute_path"] ==\n                    ORIGINAL_WORK_PREFIX + row_root + "/" + relative,',1);
change("Root published intake before acceptance projection",
 'acceptance = read_pinned_json(packet / "original641_acceptance_projection.json",',
 'root_intake = read_pinned_json(packet / "root_authority/original641_root_intake.json",\n        spec["input_pins"]["root_authority/original641_root_intake.json"]["sha256"])\n    acceptance = read_pinned_json(packet / "original641_acceptance_projection.json",',1);
change("Root intake projection identity",
 'require(acceptance["status"] == "ACCEPTED_EXACT_FIRST_FOUR_ORIGINAL_MODULES_ONLY" and',
 'require(root_intake["status"] == "PASS_FOUR_ORIGINALS_FAILED_FIFTH_RETAINED" and\n            root_intake["new_accepted_count"] == 671 and\n            root_intake["prior_accepted_count"] == 667 and\n            root_intake["failed_position"] == 5 and root_intake["unattempted"] == 21 and\n            root_intake["full_batch_success"] is False and\n            root_intake["original_console_acquisitions"] == 1 and\n            root_intake["original_console_status"] == "PERMANENTLY_CLOSED" and\n            root_intake["root_payload_acquisitions"] == 0,\n            "Published Root144 authority scope")\n    require(acceptance["schema"] == "p196-original641-accepted671-provider-metadata-projection/v1" and\n            acceptance["root_intake"]["sha256"] ==\n            spec["input_pins"]["root_authority/original641_root_intake.json"]["sha256"],\n            "Projection binds the complete published Root intake")\n    require(acceptance["status"] == "ACCEPTED_EXACT_FIRST_FOUR_ORIGINAL_MODULES_ONLY" and',1);
change("Root accepted prefix projection comparison",
 'new_targets = {row["module"]: row for row in originals}',
 'require(len(root_intake["accepted"]) == 4, "Root accepted-record cardinality")\n    for position, (origin, admitted) in enumerate(zip(originals, root_intake["accepted"]), 1):\n        require(admitted["ordinal"] == 667 + position and\n                all(admitted[k] == origin[k] for k in\n                    ("module", "source_sha256", "object_sha256", "object_bytes")) and\n                admitted["imports"] == plan["targets"][position - 1]["direct_imports"] and\n                admitted["source_bytes"] == plan["targets"][position - 1]["source_bytes"],\n                "Exact Root-admitted original metadata")\n    new_targets = {row["module"]: row for row in originals}',1);
return {source:out,stages};
}
