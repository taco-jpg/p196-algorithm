// Independent data-only source validation. Input is frozen metadata and UTF-8 source text.
function utf8(s){let a=[];for(let c of s){let n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|n>>6,128|n&63);else if(n<65536)a.push(224|n>>12,128|n>>6&63,128|n&63);else a.push(240|n>>18,128|n>>12&63,128|n>>6&63,128|n&63);}return a;}
function sha256(s){const D=utf8(s),n=D.length,K=[],H=[],P={};for(let c=2;K.length<64;c++)if(!P[c]){for(let j=c;j<400;j+=c)P[j]=true;if(H.length<8)H.push(Math.sqrt(c)*4294967296|0);K.push(Math.pow(c,1/3)*4294967296|0);}D.push(128);while(D.length%64!==56)D.push(0);for(let i=3;i>=0;i--)D.push(Math.floor(n/536870912)>>>i*8&255);for(let i=3;i>=0;i--)D.push(n*8>>>i*8&255);const R=(x,k)=>x>>>k|x<<32-k;for(let p=0;p<D.length;p+=64){let W=[];for(let i=0;i<16;i++)W[i]=D[p+4*i]<<24|D[p+4*i+1]<<16|D[p+4*i+2]<<8|D[p+4*i+3];for(let i=16;i<64;i++){let x=W[i-15],y=W[i-2];W[i]=W[i-16]+(R(x,7)^R(x,18)^x>>>3)+W[i-7]+(R(y,17)^R(y,19)^y>>>10)|0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){let t=h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^((~e)&g))+K[i]+W[i]|0,u=(R(a,2)^R(a,13)^R(a,22))+((a&b)^(a&c)^(b&c))|0;h=g;g=f;f=e;e=d+t|0;d=c;c=b;b=a;a=t+u|0;}[a,b,c,d,e,f,g,h].forEach((x,i)=>H[i]=H[i]+x|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

function validateIndependent(input) {
  const checks=[];
  function check(id, ok, details) {checks.push({id,passed:!!ok,...(details===undefined?{}:{details})});if(!ok)throw Error(id);}
  const fs=input.files, names=Object.keys(fs), source=fs["RootEightPhaseTenTwelveOneTwoFour.lean"];
  const parse=(p)=>JSON.parse(fs[p]);
  const manifest=parse("manifest.json"), reg=parse("registry.json"), inv=parse("file_inventory.json");
  const deps=parse("dependency_bindings.json"), statements=parse("endpoint_statements.json");
  check("author_tree_exact",input.author_tree==="c049a73e25ac283faa9972e643e2299757d60cf9");
  check("all_15_tree_files",names.length===15&&input.tree.filter(x=>x.type==="blob").length===15);
  check("all_67925_utf8_bytes",names.reduce((n,p)=>n+utf8(fs[p]).length,0)===67925);
  check("safe_unique_paths",new Set(names).size===names.length&&names.every(p=>!p.startsWith("/")&&!p.split("/").includes("..")));
  for(const f of input.tree.filter(x=>x.type==="blob"))check("tree_size:"+f.path,typeof fs[f.path]==="string"&&utf8(fs[f.path]).length===f.size);
  check("inventory_exact_14_nonself_paths",inv.files.length===14&&JSON.stringify(inv.files.map(x=>x.path).sort())===JSON.stringify(names.filter(x=>x!=="file_inventory.json").sort()));
  for(const f of inv.files)check("inventory_hash:"+f.path,sha256(fs[f.path])===f.sha256&&utf8(fs[f.path]).length===f.utf8_bytes);
  check("source_pin",sha256(source)==="dfe50aee44a785abb2c6e6234fa99d303d79d0aeb9a4a22c2c8c7bab41d18108"&&utf8(source).length===5756);
  check("manifest_scope",manifest.module_count===1&&manifest.endpoint_count===2&&manifest.outside_completion29===true);
  check("manifest_source_row",manifest.modules.length===1&&manifest.modules[0].source_sha256===sha256(source)&&manifest.modules[0].source_utf8_bytes===5756);
  const imports=Array.from(source.matchAll(/^import\s+(\S+)\s*$/gm),m=>m[1]);
  check("ordered_imports",JSON.stringify(imports)===JSON.stringify(manifest.modules[0].imports));
  check("registry_same_module_endpoints",reg.module===manifest.modules[0].module&&JSON.stringify(reg.endpoints)===JSON.stringify(manifest.modules[0].endpoints));
  const prints=Array.from(source.matchAll(/^#print axioms (\S+)\s*$/gm),m=>"UniformCapLeftTailDynamics."+m[1]);
  check("exact_registered_prints",JSON.stringify(prints)===JSON.stringify(reg.endpoints));
  check("public_headers_count",Object.keys(statements).length===2);
  for(const e of reg.endpoints){const n=e.split(".").at(-1);const begin=source.indexOf("theorem "+n);const end=source.indexOf(":= by",begin);check("public_header:"+n,begin>=0&&end>begin&&source.slice(begin,end+2)===statements[e].header&&begin===statements[e].start);}
  check("accounting_namespace_open",source.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
  check("no_proof_escape",!/(^|\s)(sorry|admit|native_decide|unsafe)(\s|$)|^\s*(?:private\s+)?axiom\s|run_tac/m.test(source));
  check("no_new_scalar_enumeration",!/(decide\s*\+kernel|fin_cases|interval_cases|native_decide)/.test(source));
  check("explicit_same_Q_rejection",source.includes("returning_phase10_six_fourteen_rejected\n        Q h R z hz hrow10 h6 h14"));
  check("explicit_same_B_prefix_call",source.includes("Q h R z hz hrow10 V B hrow13 hrow14 htrace hB12 hlater hhead2"));
  check("single_original_B_producer",(source.match(/returning_phase12_two_twelve_one_second_states Q h P h12/g)||[]).length===1);
  check("original_terminal_words",source.includes("Q 11=(9::11::T)++[10]")&&source.includes("(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2]"));
  check("original_T_bounds_guard_nonempty",source.includes("∃ T, bounded T ∧ T≠[] ∧ exitCarry T.reverse 1=1"));
  check("head10_alternative_preserved",source.includes("(B.headD 0=10 ∧ PhaseFifteenHeadTenSecond Q V)"));
  const core=JSON.parse(input.accepted_core_text);
  check("accepted426_core_exact",sha256(input.accepted_core_text)==="4bbd2eb62408512c3e6bf7e4a3afb64ae226ccf250d01b18b692519b65a3832d"&&core.pairs.length===426);
  const tuple=core.pairs.find(x=>x.module===deps.accepted_API_tuple.module);
  check("accepted_API_tuple",tuple&&["module","source_sha256","object_sha256"].every(k=>tuple[k]===deps.accepted_API_tuple[k])&&JSON.stringify(tuple.imports)===JSON.stringify(deps.accepted_API_tuple.imports));
  check("accepted_API_source_bytes",sha256(fs["accepted_support/RootEightPhaseElevenEnds.lean"])===tuple.source_sha256);
  for(const p of deps.pending_sources){const rel="dependency_sources/"+p.module.split(".").at(-1)+".lean";check("pending_snapshot:"+p.module,sha256(fs[rel])===p.source_sha256&&!core.pairs.some(x=>x.module===p.module));}
  for(const p of manifest.pending_direct_dependencies){const rel=p.module.endsWith("TwoFourPrefix")?"adopted_reviews/two_four_env_review.json":"adopted_reviews/six_fourteen_cap_review.json";check("adopted_review:"+p.module,sha256(fs[rel])===p.review_sha256&&fs[rel].includes(p.source_sha256));}
  return {schema:"p196-independent-source-data-validation/v1",status:"PASS",execution_context:"CLOUD_V8_DATA_ONLY_NATIVE_OFFLINE",check_count:checks.length,checks,compiler_calls:0,checker_calls:0,numeric_queries:0,intake_calls:0,object_reads:0,accepted_proof_replays:0,scope:"Exact source, metadata, immutable blob bindings, accepted tuple, and existing interface checks only; no Lean elaboration or proof execution."};
}
