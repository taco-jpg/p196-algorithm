
const checks = [];
function check(name, ok) { checks.push({name, pass:!!ok}); if (!ok) throw new Error(name); }
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const tuple=p=>({module:p.module,source_sha256:p.source_sha256,object_sha256:p.object_sha256,imports:p.imports});
const raw=inputs.author["RootEightPhaseFortyEightNineExclusionRaw.lean"];
const physical=inputs.author["original_physical_source.lean.txt"];
check("raw SHA256",H.sha256(raw)==="052c14be1dab595cfe4eaca59edd26003de53a885a8d586473bf49df32347660");
check("raw bytes",H.utf8(raw).length===5851);
check("raw Git blob",H.gitBlobOfText(raw,H.utf8)==="265bcc019df93f8969c3d78b863706501b46f8a5");
check("physical SHA256",H.sha256(physical)==="c3caa7ae6953d10d927c85769c39c66dad532f648b819d95ebcf0ddc1f7d69fd");
check("physical bytes",H.utf8(physical).length===12154);
check("physical Git blob",H.gitBlobOfText(physical,H.utf8)==="ac6a210749020c0aaa4cb5d58a99c37d92f5fce0");
for (const row of inputs.readbacks) {
  const text=inputs.author[row.path];
  check("author current path "+row.path, row.full_current_patch_exact===true);
  check("author bytes "+row.path,H.utf8(text).length===row.bytes);
  check("author SHA256 "+row.path,H.sha256(text)===row.sha256);
  check("author Git "+row.path,H.gitBlobOfText(text,H.utf8)===row.git_blob);
}
const declarations=JSON.parse(inputs.author["complete_headers_and_bodies.json"]);
const names=["phase48_nine_one_factor","phase48_nine_head_eighteen","phase48_aligned_high_head_bound","phase48_nine_one_impossible"];
check("four exact declaration names",same(declarations.map(x=>x.name),names));
for (const row of declarations) {
  check("current full declaration "+row.name,raw.includes(row.body));
  check("original full declaration "+row.name,physical.includes(row.original_body));
  check("unchanged complete header "+row.name,row.header===row.original_header);
  check("exact body inverse "+row.name,row.body.replaceAll("ffba_phase48_nine_raw_reverse_digits_cons","ffba_twelve_nine_nine_reverse_digits_cons")===row.original_body);
}
check("exactly four theorem declarations",(raw.match(/^(?:private )?theorem /gm)||[]).length===4);
check("one public theorem",(raw.match(/^theorem /gm)||[]).length===1);
check("one audit",(raw.match(/^#print axioms /gm)||[]).length===1);
check("exact public audit",raw.includes("\n#print axioms phase48_nine_one_impossible\n"));
check("no sorry/admit/axiom declaration",!/\b(sorry|admit)\b|^\s*(?:private\s+)?axiom\s/m.test(raw));
const expectedImports=["P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond","Lean.PrivateName"];
check("exact direct imports",same([...raw.matchAll(/^import (.+)$/gm)].map(m=>m[1]),expectedImports));
check("literal bounded namespace",raw.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge"));
check("single raw namespace",raw.includes("namespace PhaseFortyEightNineExclusionRaw"));
for(const setting of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])
  check("retained option "+setting,raw.includes(setting)&&physical.includes(setting));
const contracts=JSON.parse(inputs.author["project_contracts.json"]);
for(const row of contracts.contracts) check("project contract "+row.name,H.sha256(row.contract)===row.contract_sha256);
check("copied complete residual",raw.includes(contracts.residual.contract));
check("residual contract SHA256",H.sha256(contracts.residual.contract)===contracts.residual.contract_sha256);
check("residual exact accepted608 raw",inputs.oldRaw.includes(contracts.residual.contract));
check("exact accepted private module",raw.includes(String.fromCharCode(96)+contracts.private_alias_target.module));
check("exact accepted private declaration",raw.includes(String.fromCharCode(96)+contracts.private_alias_target.name));
check("no old alias in raw",!raw.includes("ffba_twelve_nine_nine_reverse_digits_cons"));
check("alias one definition one use",(raw.match(/ffba_phase48_nine_raw_reverse_digits_cons/g)||[]).length===2);
for(const row of JSON.parse(inputs.author["standard_contracts.json"]))
  check("standard contract "+row.name,H.sha256(row.contract)===row.contract_sha256);
const closure=JSON.parse(inputs.author["accepted81_closure.json"]);
const core=JSON.parse(inputs.coreText), oldCore=JSON.parse(inputs.oldCoreText), oldClosure=JSON.parse(inputs.oldClosureText), copy=JSON.parse(inputs.copySpecText);
check("exact closure SHA256",H.sha256(inputs.author["accepted81_closure.json"])==="e741a9d23bdd99049be22436cc12a175658be1f5eb64eb38e8783e98ae9ff9db");
check("current core SHA256",H.sha256(inputs.coreText)==="039db2c63c676028ab7fe916404a9e5a0eb412f7d7c85b04627fafe62fe4a706");
check("historical provider core SHA256",H.sha256(inputs.oldCoreText)==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
check("current authority608",core.accepted_count===608&&core.pairs.length===608);
check("historical607 literal prefix",same(core.pairs.slice(0,607),oldCore.pairs));
check("current subject exact",closure.subject.source_sha256===H.sha256(raw)&&closure.subject.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightNineExclusionRaw");
check("closure current608 authority",closure.authority.accepted_count===608&&closure.authority.core_sha256===H.sha256(inputs.coreText));
check("same81 pair sequence",same(closure.pairs,oldClosure.pairs)&&closure.pairs.length===81);
check("maximum ordinal445",Math.max(...closure.pairs.map(x=>x.accepted_ordinal))===445);
const cmap=new Map(core.pairs.map(x=>[x.module,x])), smap=new Map(copy.pairs.map(x=>[x.module,x]));
check("current target not accepted",!cmap.has(closure.subject.module));
check("same copy225 cardinality",copy.pairs.length===225);
for (const row of closure.pairs) {
  check("exact current accepted tuple "+row.module,same(tuple(row),tuple(cmap.get(row.module))));
  check("exact selected225 tuple "+row.module,smap.has(row.module)&&same(tuple(row),tuple(smap.get(row.module))));
  check("exact accepted ordinal "+row.module,core.pairs[row.accepted_ordinal-1].module===row.module);
}
const visited=new Set();
function visit(m){ if(!m.startsWith("P196."))return; check("closure availability "+m,cmap.has(m)); if(visited.has(m))return;visited.add(m);for(const i of cmap.get(m).imports)visit(i); }
for(const m of expectedImports)visit(m);
check("exact reachable project closure",same([...visited].sort(),closure.pairs.map(x=>x.module).sort()));
check("no accepted608 object required",!closure.pairs.some(x=>x.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightThirteenPullbackRaw"));
check("adopted full Root c3 peer",H.sha256(inputs.author["adopted_full_root_peer.json"])==="901e00eac1b6d185cfb3fb13badb36e9df70e4459e4e6bfa1568c2809af4395e");
check("adopted original608 acceptance",H.sha256(inputs.author["native608_acceptance.json"])==="2bdb91a82b056e558608331125a823410a1936deb321420c401852bbe6451341");
return {schema:"p196-native609-independent-raw-extraction-data-checks/v1",status:"PASS",checks_count:checks.length,checks,proof_execution:false,acceptance_execution:false,payload_read:false};
