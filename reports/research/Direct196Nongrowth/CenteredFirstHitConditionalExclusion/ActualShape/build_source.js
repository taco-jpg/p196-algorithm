"use strict";
const P=new Function(input.parser_code+";return {decl,prop,compact};")();
const rich=P.decl(input.dependencies.rich_source.raw,"theorem actual196_older_third_group3_matched_nine_exit");
const two=P.decl(input.dependencies.two_rank_source.raw,"theorem actual196_incoming_clock00111_two_rank_refined");
const qualified=two.result.replace(/(?<!\.)\bretainedTriples\b/g,"ActualElevenTwoRankRefinedClock00111.retainedTriples").replace(/(?<!\.)\bretainedQuadruples\b/g,"ActualElevenTwoRankRefinedClock00111.retainedQuadruples");
function canon(n){return n.kind==="atom"?["atom",P.compact(n.raw)]:["and","or","arrow"].includes(n.kind)?[n.kind,canon(n.left),canon(n.right)]:[n.kind,P.compact(n.binders),canon(n.body)];}
const target=JSON.stringify(canon(P.prop(qualified))),paths=[];
function visit(n,path){if(JSON.stringify(canon(n))===target)paths.push(path);if(n.kind==="and"){visit(n.left,path.concat(1));visit(n.right,path.concat(2));}}
visit(P.prop(rich.result),[]);
if(paths.length!==1)throw Error("expected unique literal retained two-rank result");
const path=paths[0].map(x=>"."+x).join("");
const f=input.fragments;
const header="theorem "+input.endpoint+"\n    "+rich.domain+" :\n    "+f.result;
const proof=f.proofFirst.replace("__TWO_PATH__",path)+f.mapBlock+"  have hCentered :=\n"+f.centerCall+f.proofLast;
const source=f.prelude+"\n-- Two private canonical-map helpers copied literally from rich R3.\n"+f.reuseHelpers+"\n"+f.tableHelper+"\n"+header+proof+"\n#print axioms "+input.endpoint+"\nend "+input.module+"\n";
const opens=f.prelude.split("\n").filter(x=>x.startsWith("open ")||x.startsWith("set_option ")).join("\n");
const audit="import "+input.module+"\n"+opens+"\n\n#check @"+input.module+"."+input.endpoint+"\n#print "+input.module+"."+input.endpoint+"\n#print axioms "+input.module+"."+input.endpoint+"\n\n"+header.replace("theorem "+input.endpoint,"example")+" := by\n  exact "+input.module+"."+input.endpoint+" "+rich.names.join(" ")+"\n";
const endpoints=JSON.stringify({module:input.module,status:"SOURCE_ONLY_UNCOMPILED",endpoints:[{name:input.module+"."+input.endpoint,arguments:rich.names.length,complete_header:header}],scope:input.scope},null,2)+"\n";
const provenance=JSON.stringify({schema:"p196-centered-shape-provenance-v1",original_domain:rich.domain,original_arguments:rich.names,retained_two_rank_projection:path,exact_helper_copy_source:input.dependencies.rich_source.pin,exact_canonical_map_block_copy:true,physical_center_call:"literal R3 midpoint caller list with only endpoint changed to physical_matched_nine_exact_center",guard_retention:input.scope.retained_guards,whole_parent_available:"Imported unchanged richR3 theorem; new endpoint is a narrow consequence, not a replacement",no_new_table:"Only projection from the existing accepted eleven-entry retainedQuadruples list",source_only:true},null,2)+"\n";
return {source,audit,endpoints,provenance};
