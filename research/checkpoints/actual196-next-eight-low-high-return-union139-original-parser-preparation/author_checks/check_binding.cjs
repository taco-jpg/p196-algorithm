"use strict";
function canon(v){return Array.isArray(v)?"["+v.map(canon).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}":JSON.stringify(v);}
function run(I,H){
 const checks=[],ck=(label,x)=>checks.push({label,pass:!!x}),eq=(a,b)=>canon(a)===canon(b),b=I.binding,a=I.bound_api,c=I.bound_contract,F=I.files,conf=I.cfg;
 ck("actual parser core",b.parser_core===b.actual_commit.sha&&b.actual_commit.tree.sha===b.parser_tree);
 ck("sole runtime-author parent",b.actual_commit.parents.length===1&&b.actual_commit.parents[0].sha===conf.runtime_author_final&&b.source_parent===conf.runtime_author_final);
 let parent=b.parser_tree;for(const e of b.actual_path_chain){ck("actual path component "+e.path,e.parent_tree===parent&&e.type==="tree");parent=e.sha;}
 ck("actual parser subtree",parent===b.parser_subtree&&b.actual_recursive_tree.sha===b.parser_subtree&&!b.actual_recursive_tree.truncated);
 const leaves=Object.fromEntries(b.actual_recursive_tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 ck("all15 source leaves",Object.keys(b.files).length===15&&Object.keys(leaves).length===15);
 for(const [path,pin]of Object.entries(b.files)){ck("actual core leaf "+path,leaves[path]?.sha===pin.git_blob&&leaves[path]?.size===pin.bytes);ck("whole core input "+path,eq(H(F[path]),pin));}
 ck("bound complete source parser",eq(b.parser_pin,H(F["native_transcript_parser.cjs"]))&&eq(a.parser_pin,b.parser_pin)&&eq(c.current_parser_pin,b.parser_pin));
 ck("bound complete static",eq(b.static_pin,H(F["STATIC_INPUTS.json"]))&&eq(a.complete_static_pin,b.static_pin)&&eq(c.current_static_pin,b.static_pin));
 ck("bound generic",eq(b.generic_pin,H(F["native_transcript_parser.cjs"].slice(0,25151)))&&eq(a.generic_pin,b.generic_pin));
 ck("bound API actual core",a.source_core===b.parser_core&&c.parser_core===b.parser_core&&c.source_identity_binding_pending===false);
 ck("bound current runtime",b.runtime_core===conf.runtime_core&&b.runtime_binding===conf.runtime_binding&&a.native_core===conf.runtime_core&&c.runtime_core===conf.runtime_core&&a.native_binding===conf.runtime_binding&&c.runtime_binding===conf.runtime_binding);
 ck("complete bound contract copies",eq(b.current_source_api,a)&&eq(b.current_parser_contract,c));
 const olda=JSON.parse(F["API_BINDINGS.json"]),oldc=JSON.parse(F["PARSER_CONTRACT.json"]);olda.source_core=b.parser_core;olda.status="CURRENT_NATIVE_AND_PARSER_SOURCE_BOUND_REVIEW_PENDING";oldc.parser_core=b.parser_core;oldc.status="CURRENT_SOURCE_BOUND_INDEPENDENT_PARSER_REVIEW_PENDING";oldc.source_identity_binding_pending=false;
 ck("only declared API identity fields",eq(olda,a));ck("only declared contract identity fields",eq(oldc,c));
 ck("fixed8 bound counts",eq(b.scope,conf.scope)&&eq(a.scope,b.scope)&&eq(c.scope,b.scope));
 ck("current distinct-review requirement",b.distinct_current_review_required&&b.current_author===conf.author&&b.current_runtime_author===conf.author&&c.excluded_current_reviewer===conf.author);
 ck("actual future identity absent",b.actual_future_identity===null&&a.actual_future_identity===null&&c.actual_future_identity===null);
 for(const k of ["parser_invocations","synthetic_parser_invocations","old_review_replays","original_requests","archive_requests","opaque_body_reads","native_invocations","ref_mutations"])ck("zero "+k,b[k]===0);
 const failures=checks.filter(x=>!x.pass);return{schema:"p196-fixed-eight-low-high-parser-binding-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,failures,checks};
}
module.exports={run};
