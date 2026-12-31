import fs from "node:fs";
import crypto from "node:crypto";
const H={utf8:s=>Buffer.from(s,"utf8"),sha256:s=>crypto.createHash("sha256").update(s,"utf8").digest("hex")};
const G=s=>{const b=Buffer.from(s,"utf8");return crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0","utf8")).update(b).digest("hex");};
function verify(D,H,G) {
 const checks=[];
 const check=(name,pass,details={})=>checks.push({name,pass:!!pass,...details});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:G(s)});
 const norm=s=>s.replace(/\s+/g," ").trim();
 const imports=s=>[...s.matchAll(/^import ([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const P=JSON.parse(D.selected_plan_text),B=JSON.parse(D.parent_plan_text),O=JSON.parse(D.original_plan_text);
 check("selected source exact pin",same(pin(D.source),D.source_pin));
 check("selected audit exact pin",same(pin(D.audit),D.audit_pin));
 check("selected plan exact pin",same(pin(D.selected_plan_text),D.selected_plan_pin));
 check("parent plan complete identity",same(pin(D.parent_plan_text),D.parent_plan_pin)&&D.parent_plan_pin.git_blob==="bd339621580240b323d021dc4b6fc0c6ea49377a");
 check("original source complete identity",same(pin(D.original_source),D.original_source_pin));
 check("original plan complete identity",same(pin(D.original_plan_text),D.original_plan_pin));
 check("three fully specified target endpoints",same(P.targets[0].theorem_endpoints,D.expected_endpoints)&&P.targets[0].full_theorem_count===3&&P.targets[0].definition_count===0);
 check("target source/audit binds selected bytes",same(P.targets[0].source,D.source_pin)&&same(P.targets[0].audit,D.audit_pin));
 check("imports exactly the existing 136 closure",same(imports(D.source),["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn","P196.Actual196TwoFourteenPZeroAOneNineNineEleven"]));
 check("no pending provider",Object.keys(P.pending_providers).length===0&&P.pending_provider_count===0);
 check("136 whole provider records retained",same(P.providers,B.providers)&&Object.keys(P.providers).length===136);
 const graph={};
 for(const [m,row] of Object.entries(P.providers)){
  const s=D.provider_sources[m];
  check("provider full body exists: "+m,typeof s==="string");
  if(typeof s!=="string")continue;
  for(const k of ["bytes","sha256","git_blob"])check("provider source "+k+": "+m,pin(s)[k]===row.source[k]);
  check("provider whole original row: "+m,same(row,B.providers[m]));
  check("provider source imports: "+m,same(imports(s),row.imports));
  graph[m]=imports(s);
 }
 const target=P.targets[0].module;graph[target]=imports(D.source);
 check("all graph imports retain exact bodies",same(graph,P.graph));
 const seen=new Set(),active=new Set(),roots=new Set(),order=[],errors=[];
 function dfs(m){
  if(!m.startsWith("P196.")){roots.add(m);return;}
  if(active.has(m)){errors.push("cycle "+m);return;}
  if(seen.has(m))return;
  if(!graph[m]){errors.push("missing "+m);return;}
  active.add(m);for(const i of graph[m])dfs(i);active.delete(m);seen.add(m);order.push(m);
 }
 dfs(target);
 check("acyclic complete minimal 137-node graph",errors.length===0&&seen.size===137&&Object.keys(graph).length===137,{errors});
 check("exact topological order",same(order,P.topological_order));
 check("standard external roots Lean/Std",same([...roots].sort(),["Lean","Std"]));
 check("208 actual project edges",Object.values(graph).flat().filter(x=>x.startsWith("P196.")).length===208&&P.project_import_edges===208);
 const r=D.binding_repair;
 check("uncons binding forward is exact",D.original_source.split(r.before).length===2&&D.original_source.replace(r.before,r.after)===D.source);
 check("uncons binding inverse is exact",D.source.split(r.after).length===2&&D.source.replace(r.after,r.before)===D.original_source);
 check("every declaration body literal across binding fix",D.source.slice(D.source.indexOf("private theorem "))===D.original_source.slice(D.original_source.indexOf("private theorem ")));
 check("repair audit remains literal",same(r.audit_unchanged,D.audit_pin));
 check("original and selected accepted rows literal",same(O.providers,P.providers)&&same(O.pending_providers,P.pending_providers));
 for(const a of D.api_declarations){
  const s=D.provider_sources[a.module];
  check("API complete slice: "+a.module+"."+a.name,s.slice(a.start,a.end)===a.text);
  check("API declaration identity: "+a.name,same(pin(a.text),a.declaration_pin));
  check("API source binds original provider: "+a.name,same(a.source,P.providers[a.module].source));
  check("API visible/private qualification: "+a.name,a.private===/^private /.test(a.text)&&new RegExp("^(?:private )?(?:theorem|def|lemma|abbrev) "+a.name+"\\b").test(a.text));
 }
 const u=D.api_declarations.find(a=>a.name==="overflow_uncons");
 check("selected overflow_uncons is public Slice01",u&&!u.private&&u.module==="P196.Actual196FourteenSourceNineReturnSlice01"&&D.source.includes("(overflow_uncons growing_prefix_frame image_four actual_width_four_positive)"));
 const aliasSpecs=[
  ["Ten","ng_cell","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],
  ["Ten","ng_old_inverse","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],
  ["Ten","ng_zero_zero_nine_bit","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],
  ["Nine","five_fifteen_source_boundary","P196.Actual196TwoFourteenPZeroAOneNineNineEleven","Actual196TwoFourteenPZeroAOne"],
  ["Nine","two_four_seventeen_growing_impossible","P196.Actual196TwoFourteenPZeroAOneNineNineEleven","Actual196TwoFourteenPZeroAOne"]
 ];
 for(const [macro,name,module,namespace] of aliasSpecs){
  const a=D.api_declarations.find(a=>a.name===name&&a.module===module);
  check("official private reuse: "+name,!!a&&a.private&&a.namespace===namespace&&D.source.includes("accepted49155"+macro+"["+name+"]"));
 }
 check("both macros construct official private names",D.source.split("Lean.mkPrivateNameCore supplier (space ++ n.getId)").length===3);
 const decls=[...D.source.matchAll(/^theorem ([A-Za-z0-9_]+)\n/gm)];
 check("exactly three new public declarations",decls.length===3);
 const auditTypes=[...D.audit.matchAll(/^example([\s\S]*?) :=\n/gm)].map(x=>norm(x[1]));
 check("exactly three full audit assertions",auditTypes.length===3);
 for(let i=0;i<decls.length;i++){
  const d=decls[i],start=d.index+d[0].length-1,end=D.source.indexOf(" := by",start),type=D.source.slice(start,end);
  const expected="(t L : Nat) (d : Nat → Nat) (room : 6≤L) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=["+D.expected_heads[i].join(",")+"]) : False";
  check("full exact public contract "+d[1],norm(type)===norm(expected));
  check("full exact audit contract "+d[1],auditTypes[i]===norm(type));
  check("direct audit application "+d[1],D.audit.includes(D.expected_endpoints[i]+" t L d room can head"));
  check("source and audit axiom prints "+d[1],D.source.includes("#print axioms "+D.expected_endpoints[i])&&D.audit.includes("#print axioms "+D.expected_endpoints[i]));
 }
 check("no admission or new axiom",!/\b(sorry|admit|axiom)\b/.test(D.source.replace(/^#print axioms .+$/gm,""))&&!/\bunsafe\b/.test(D.source));
 check("no accepted helper proof declaration copied",aliasSpecs.every(([,n])=>!new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").test(D.source)));
 check("only one main actual row selected",D.source.split("ZeroGapASecondActual.previous_columns t L d positive can").length===2);
 check("head-one mode reuses accepted same-row supplier",D.source.includes("actual_head_one_growing_predecessor t L d positive (by omega) can first"));
 check("2417 mode reuses accepted full-fourth obstruction",D.source.includes("(accepted49155Nine[two_four_seventeen_growing_impossible] 12)"));
 check("both actual NG transfers retain same x/K",D.source.includes("(t-1) K x (by omega) canX source5")&&D.source.split("(t-1) K x (by omega) canX source5").length===3);
 check("source width and growing width explicit",D.source.includes("have width : K+1=L")&&D.source.includes("have width : K=L")&&D.source.includes("have sourceRoom : 5≤K"));
 check("last reverse input retained in 128163",D.source.includes("(small : lowDigit a r≤3)")&&D.source.includes("have small : lowDigit c u≤3")&&D.source.includes("w r u c hw hr hu hc hy4 hv3 small"));
 check("4915516 last reflected bit is bounded not fixed",D.source.includes("(15+u)%10≤6")&&D.source.includes("u=0 ∨ u=1")&&!D.source.includes("have uone"));
 const run=new Function(D.diagnostic_code.replace("export function runDiagnostic","function runDiagnostic")+"; return runDiagnostic();");
 const computed=run();
 check("complete scalar result reproducible",same(computed,D.diagnostic_result));
 const C=computed.cases;
 check("NG4915516 exact complete port profile",same(C.nongrowing4915516,[{source:[2,4,17,12,7],low:[0,0,1,1,0],far:[0,1,1,0,1]}]));
 check("NG2417127 exact complete port profile",same(C.nongrowing2417127,[{source:[1,2,8,16,3],low:[0,0,0,1,0],far:[0,0,1,0,0]}]));
 check("G4915516 and G128163 exhaustive empty",C.growing4915516.length===0&&C.growing128163.length===0);
 check("152 scalar assignments retain all bits",computed.tested_last_scalar_inputs===152&&computed.growing128163_scalar_counterexamples.length===0&&computed.growing12816_penultimate_candidates.length===5);
 check("terminal 12816 reverse digit at least eight",computed.growing12816_penultimate_candidates.every(x=>x.reverse_digit>=8));
 check("both 49155 final reverse bits retained",same(computed.growing49155_prefix.map(x=>x.far[3]),[0,1]));
 check("growing 49155 fifth at most fifteen",computed.growing49155_possible_fifth.length>0&&Math.max(...computed.growing49155_possible_fifth)===15);
 check("bounded exact-name dedup retained",D.dedup.exact_name_searches.length===3&&D.dedup.existing_guarded_suppliers.length>=8);
 check("owned comment exact scope retained",D.dedup.owned_comment_id===8195182063&&D.dedup.scope_body.includes("4915516"));
 check("source-only counters remain zero",D.native_actions===0&&D.accepted_rebuilds===0&&D.accepted_replays===0&&D.object_acquisitions===0&&P.native_actions===0);
 return {schema:"p196.four_nine_fifteen_five_sixteen.author_checks.v1",status:checks.every(x=>x.pass)?"PASS_AUTHOR_STATIC_ONLY_NATIVE_PENDING":"AUTHOR_CHECK_FINDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,source:D.source_pin,audit:D.audit_pin,plan:D.selected_plan_pin,qualification:D.qualification,native_actions:0};
}
const D=JSON.parse(fs.readFileSync(process.argv[2]??"author_inputs.json","utf8"));
const report=verify(D,H,G);process.stdout.write(JSON.stringify(report,null,2)+"\n");if(report.failed)process.exitCode=1;
