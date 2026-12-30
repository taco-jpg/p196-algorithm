"use strict";
function run(I,H){
 const checks=[],check=(label,ok)=>checks.push({label,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const r=I.repair,o=I.original,s=I.selected,b=r.delta.before,a=r.delta.after;
 const pin=(x,p)=>H.utf8(x).length===p.bytes&&H.sha256(x)===p.sha256;
 const op=JSON.parse(I.original_plan),sp=JSON.parse(I.selected_plan);
 check("original source pin",pin(o,r.original_source));
 check("selected source pin",pin(s,r.selected_source));
 check("unchanged audit pin",pin(I.audit,r.unchanged_audit));
 check("one original namespace line",o.split(b).length===2);
 check("one corrected namespace line",s.split(a).length===2);
 check("exact forward replacement",o.replace(b,a)===s);
 check("exact full inverse",s.replace(a,b)===o);
 check("zero byte-length delta",H.utf8(o).length===H.utf8(s).length&&r.delta.byte_delta===0);
 const cut=x=>x.slice(x.indexOf("private theorem five_one_fifteen_fourteen_mode"));
 check("all private theorem and later bodies literal",cut(o)===cut(s));
 const pub=x=>x.slice(x.indexOf("def FiveOneFifteenFourteenEarlierAt"));
 check("whole public predicate/proof/prints literal",pub(o)===pub(s));
 const imports=x=>[...x.matchAll(/^import\s+[^\n]+/gm)].map(x=>x[0]);
 check("imports literal",eq(imports(o),imports(s)));
 check("supplier module unchanged",s.includes("let supplier := "+String.fromCharCode(96)+"P196.Actual196TwoFourteenOuterLastRows"));
 check("actual supplier source pin",pin(I.supplier_source,r.supplier.source));
 check("actual namespace in defining source",I.supplier_source.includes("namespace Actual196TwoFourteenOuterAncestry\n"));
 check("private declaration exists",I.supplier_source.includes("private theorem growing_plus_nine_balance"));
 check("namespace precedes that private declaration",I.supplier_source.indexOf("namespace Actual196TwoFourteenOuterAncestry")<I.supplier_source.indexOf("private theorem growing_plus_nine_balance"));
 const calls=x=>[...x.matchAll(/accepted51514Last\[growing_plus_nine_balance\]/g)].length;
 check("both existing macro calls literal",calls(o)===2&&calls(s)===2);
 check("all124 supplier rows literal",eq(op.providers,sp.providers)&&Object.keys(sp.providers).length===124);
 check("project graph literal",eq(op.graph,sp.graph));
 check("topological order literal",eq(op.topological_order,sp.topological_order));
 check("standard runtime roots literal",eq(op.standard_runtime_roots,sp.standard_runtime_roots));
 check("pending parents remain empty",eq(op.pending_providers,sp.pending_providers));
 check("public target audit literal",eq(op.targets[0].audit,sp.targets[0].audit));
 const {source:oldSource,...ot}=op.targets[0],{source:newSource,...st}=sp.targets[0];
 check("all other target metadata literal",eq(ot,st));
 check("selected source joined to new plan",eq({git_blob:newSource.git_blob,bytes:newSource.bytes,sha256:newSource.sha256},r.selected_source));
 check("source-only status remains",op.status===sp.status&&sp.status==="SOURCE_ONLY_UNCOMPILED");
 check("no native or replay",r.native_actions===0&&r.accepted_proof_replays===0);
 return {schema:"p196-51514-namespace-delta-author-check-v2",status:checks.every(x=>x.ok)?"SOURCE_ONLY_DELTA_CHECK_PASS":"DELTA_FINDING",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,qualification:"Author mechanical delta checks only. Env owns the independent whole-source/API peer and must bind this successor additively.",native_actions:0,accepted_proof_replays:0};
}
if(typeof module!=="undefined"&&require.main===module){
 const fs=require("fs"),crypto=require("crypto"),I=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 const H={utf8:s=>Buffer.from(s,"utf8"),sha256:s=>crypto.createHash("sha256").update(s,"utf8").digest("hex")};
 const r=run(I,H);process.stdout.write(JSON.stringify(r,null,2)+"\n");process.exitCode=r.failed?1:0;
}
