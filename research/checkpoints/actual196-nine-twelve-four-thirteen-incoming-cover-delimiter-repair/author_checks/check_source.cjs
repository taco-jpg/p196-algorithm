"use strict";
const {H}=require("./hash_runtime.cjs");
function delimiters(s){
 const stack=[],errors=[];let block=0,line=false,string=false,escape=false;
 const pairs={")":"(","]":"[","}":"{"};
 for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];
  if(line){if(c==="\n")line=false;continue;}
  if(block){if(c==="/"&&n==="-"){block++;i++;}else if(c==="-"&&n==="/"){block--;i++;}continue;}
  if(string){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')string=false;continue;}
  if(c==="-"&&n==="-"){line=true;i++;continue;}
  if(c==="/"&&n==="-"){block=1;i++;continue;}
  if(c==='"'){string=true;continue;}
  if("([{".includes(c))stack.push({char:c,index:i,line:s.slice(0,i).split("\n").length});
  else if(pairs[c]){const last=stack.pop();if(!last||last.char!==pairs[c])errors.push({char:c,index:i});}
 }
 return {unmatched:stack,errors,unterminated_block:block,unterminated_string:string};
}
function run(input){
 const checks=[];const ck=(id,pass)=>checks.push({id,pass:!!pass});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const refs=Object.fromEntries(input.refs.map(r=>[r.id,r]));const text=id=>refs[id].text;const js=id=>JSON.parse(text(id));
 for(const r of input.refs){ck("pin/"+r.id,eq(H(r.text),r.pin));ck("origin/"+r.id,/^[a-f0-9]{40}$/.test(r.origin.commit)&&r.actual_git_blob===r.pin.git_blob);}
 const s0=text("old/source"),a0=text("old/audit"),s=text("current/sources/NineTwelveFourThirteenIncomingCover.lean.txt"),a=text("current/sources/ImportedAudit.lean.txt");
 const inv0=js("old/inventory"),inv=js("current/TYPE_INVENTORY.json"),api0=js("old/api"),api=js("current/API_BINDINGS.json"),binding=js("current/ACTUAL_SOURCE_BINDING.json"),delta=js("current/REPAIR_DELTA.json"),status=js("current/SOURCE_STATUS.json");
 ck("exact-two-frames",delta.frames.length===2);
 for(const [i,before,after]of [[0,s0,s],[1,a0,a]]){const f=delta.frames[i];ck("unique-before/"+i,before.split(f.before).length===2);ck("unique-after/"+i,after.split(f.after).length===2);ck("forward/"+i,before.replace(f.before,f.after)===after);ck("inverse/"+i,after.replace(f.after,f.before)===before);ck("single-byte/"+i,H(after).bytes===H(before).bytes+1);ck("one-parenthesis/"+i,f.after.replace("))))) := by",")))) := by")===f.before);const old=delimiters(before),cur=delimiters(after);ck("old-exact-unmatched/"+i,old.unmatched.length===1&&old.unmatched[0].char==="("&&!old.errors.length);ck("current-balanced/"+i,!cur.unmatched.length&&!cur.errors.length&&!cur.unterminated_block&&!cur.unterminated_string);}
 const decls=t=>{const ms=[...t.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_']+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:t.indexOf("\nend ",m.index);const block=t.slice(m.index,end);const k=block.indexOf(":=");return{name:m[1],block,header:block.slice(0,k),body:block.slice(k)};});};
 const ds0=decls(s0),ds=decls(s);ck("declaration-count",ds.length===24&&ds0.length===24);
 for(let i=0;i<ds.length;i++){ck("declaration-order/"+i,ds[i].name===ds0[i].name);ck("literal-proof-body/"+ds[i].name,ds[i].body===ds0[i].body);if(ds[i].name!==inv.endpoints[0].split(".").pop())ck("literal-other-declaration/"+ds[i].name,ds[i].block===ds0[i].block);}
 ck("same-endpoints",eq(inv.endpoints,inv0.endpoints)&&inv.endpoints.length===2);
 for(let i=0;i<inv.endpoints.length;i++){const e=inv.endpoints[i],short=e.split(".").pop();const start=s.indexOf("theorem "+short)+("theorem "+short).length;const raw=s.slice(start,s.indexOf(":=",start));const ex=[...a.matchAll(/^example\b/gm)][i];const ar=a.slice(ex.index+"example".length,a.indexOf(":=",ex.index));ck("source-raw/"+e,raw===inv.raw_public_types[e]);ck("audit-raw/"+e,ar===raw);ck("raw-map/"+e,api.raw_public_types[e]===raw&&api.raw_expanded_types[e]===raw);ck("full-map/"+e,api.full_public_types[e]===raw.trim()&&api.full_expanded_types[e]===raw.trim());ck("inventory-four-maps/"+e,inv.raw_expanded_types[e]===raw&&inv.full_public_types[e]===raw.trim()&&inv.full_expanded_types[e]===raw.trim());ck("caller-count/"+e,inv.explicit_argument_counts[e]===10&&api.explicit_argument_counts[e]===10);ck("caller-preservation/"+e,eq(inv.argument_order[e],inv0.argument_order[e])&&eq(api.calls[e],api0.calls[e]));ck("audit-exact-call/"+e,a.includes("exact "+e+" "+inv.argument_order[e].join(" ")));ck("source-print/"+e,s.split("#print axioms "+e).length===2);ck("audit-print/"+e,a.split("#print axioms "+e).length===2);const scan=delimiters(raw);ck("type-balanced/"+e,!scan.unmatched.length&&!scan.errors.length);}
 const main=inv.endpoints[0],width=inv.endpoints[1];ck("raw-main-plus-one",H(inv.raw_public_types[main]).bytes===2478&&H(inv0.raw_public_types[main]).bytes===2477);ck("width-type-literal",inv.raw_public_types[width]===inv0.raw_public_types[width]&&H(inv.raw_public_types[width]).bytes===284);ck("type-field-preservation",inv.raw_public_types[main].replace("≤ 8))))) ","≤ 8)))) ")===inv0.raw_public_types[main]);
 ck("numeric-imported",api.explicit_imported_types===2&&api.full_type_count===2);ck("actual-source-origin",api.source_origin===input.candidate.core&&binding.source_origin===input.candidate.core);ck("actual-audit-origin",api.audit_origin===input.candidate.core&&binding.audit_origin===input.candidate.core);ck("source-pin",eq(H(s),{bytes:api.source.bytes,sha256:api.source.sha256,git_blob:api.source.git_blob}));ck("audit-pin",eq(H(a),{bytes:api.audit.bytes,sha256:api.audit.sha256,git_blob:api.audit.git_blob}));ck("core-ancestry",input.metadata.core_commit.sha===input.candidate.core&&input.metadata.core_commit.parents.length===1&&input.metadata.core_commit.parents[0].sha===input.candidate.parent);ck("binding-tree",binding.source_tree===input.metadata.core_commit.tree.sha&&binding.source_subtree===input.candidate.subtree);
 for(const r of input.refs.filter(r=>r.id.startsWith("current/")&&r.origin.commit===input.candidate.core)){const rel=r.origin.path.slice(input.candidate.prefix.length+1),leaf=input.metadata.core_prefix_tree.tree.find(x=>x.path===rel);ck("actual-core-leaf/"+rel,leaf&&leaf.type==="blob"&&leaf.sha===r.pin.git_blob&&leaf.size===r.pin.bytes);}
 ck("imports-literal",eq(s.match(/^import .+$/gm),s0.match(/^import .+$/gm)));ck("no-placeholder-or-axiom",!/(^|\s)(sorry|admit)\b|^axiom\b/m.test(s));ck("no-safety-option-change",eq(s.match(/^set_option .+$/gm),s0.match(/^set_option .+$/gm)));ck("old-approval-superseded",delta.discovery.prior_verdict==="SUPERSEDED_SOURCE_SYNTAX_CORRECTION_REQUIRED");ck("author-not-independent",binding.current_independent_review==="PENDING"&&binding.native_acceptance===false);ck("all-operation-zero",Object.values(delta.operations).every(x=>x===0)&&eq(delta.operations,status.operations));
 const failures=checks.filter(x=>!x.pass);return{schema:"p196-delimiter-successor-author-checks-v1",task:"M190R",status:failures.length?"FAIL":"SOURCE_AUTHOR_PASS_NATIVE_PENDING",passed:checks.length-failures.length,failed:failures.length,checks,failures,qualification:"Only exact current syntax/source/API/binding checks. No proof elaboration, scalar diagnostic, prior review/author suite, native/parser/original/archive replay."};
}
module.exports={run};
