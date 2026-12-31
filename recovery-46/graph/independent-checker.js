return function(H,raw){
const checks=[];const need=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id)};
const pins={"before/probe":{bytes:41559,sha256:"6d94a02324022463eafd3e642b8c946ecb3834302ce2cf22b3f323294924dab5",git_blob:"130d678ef489bbcc2b7bd08a595e6499bf59729e"},"after/probe":{bytes:47096,sha256:"8f52c286aa28c19405061c7da17d94529527308ce29fef42ef91fcfc3ed08956",git_blob:"4e7b345482089d2b9246517f1eb4f9ea5bd8c412"},"before/tests":{bytes:21258,sha256:"59c400e77b36aafd4cb9c4b59ac8fb2f0fb9b507a239a5f5f1a757f41d1a8b61",git_blob:"8230b7cc907b33e69ad59f005854698c09110391"},"after/tests":{bytes:29456,sha256:"d4d0ca710d8dcecdd30123e50bf0c73bd754624c41a83026815ed94b819facd2",git_blob:"6c76366414f30934a66e1ffdd54a863e47743ae4"}};
for(const [k,v]of Object.entries(pins))need(k+":whole",JSON.stringify(H.pin(raw[k]))===JSON.stringify(v));
function methods(s){const m=[...s.matchAll(/^    def (test\d+_\w+)\(/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,m[i+1]?.index??s.indexOf("\ndef main(",x.index)).trimEnd()]));}
const prior=methods(raw["before/tests"]),current=methods(raw["after/tests"]);need("prior32",Object.keys(prior).length===32);need("current38",Object.keys(current).length===38);
for(const k of Object.keys(prior))need("literal:"+k,prior[k]===current[k]);
const end="    return before_graph,before_weights,[CONSOLIDATION_MODULE],inverse\n";
function con(s){const i=s.indexOf("def consolidation_baseline("),j=s.indexOf(end,i);return s.slice(i,j+end.length)}
need("literal-consolidation",con(raw["before/probe"])===con(raw["after/probe"]));
const a=raw["after/probe"],t=raw["after/tests"];
for(const [id,part]of Object.entries({
 strict_current_bytes:"type(current_body) is bytes and len(current_body)<=INPUT_FILE_CAP",
 strict_offset:"type(offset) is int",
 exact_40_bytes:"len(insert)==40",
 full_inverse:"C.pin(original)==old_pin",
 current_tree:"current_tree==current[\"lean_tree\"]",
 intermediate_tree:"native_lean_tree(previous)==intermediate[\"lean_tree\"]",
 strict_weight:"type(weights.get(WIDTH_FIVE_MODULE)) is int",
 literal_import:"parsed_before==parsed_after==WIDTH_FIVE_IMPORTS",
 two_modules:"len(changed)==len(set(changed))==2",
 no_credit:'"inherited_replay_credit":0,"native_acceptance":False',
 actual38:"OWNED_CASE_COUNT=38"}))need(id,a.includes(part));
for(const name of ["test33_complete_WidthFive_and_prior_consolidation_inverse","test34_WidthFive_strict_tuple_offset_and_domain_refusals","test35_WidthFive_exact_source_splice_not_arbitrary_repair","test36_WidthFive_literal_import_and_byte_weight_guards","test37_WidthFive_whole_tree_inverse_and_prior_guards","test38_WidthFive_fresh_plans_use_current_complete_weights"])need("new:"+name,typeof current[name]==="string");
return {schema:"p196.peer.WidthFive-graph.source-read-checks.v1",status:"PASS_BOUNDED_SOURCE_ONLY",inputs:pins,checks,condition_count:checks.length,python_executed:false,native_executed:false,source_modified:false};
};