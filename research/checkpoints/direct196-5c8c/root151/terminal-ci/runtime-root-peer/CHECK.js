function review(i){
 const H=new Function(i.integrity.body)(),checks=[];
 const check=(name,pass,evidence)=>checks.push({name,passed:!!pass,evidence});
 const pins=[
 ["helper","1200836533ac014fc57f8be9f532a70b0173ad12",41320,"ba097e27c76906c4e6793428f9ff357f8fcd99985ee4d0b5ab249e612f3f3ade"],
 ["common","f11b611f6815f44ae6f966712e0df0a22e49fc83",14539,"9aa2e7a90c548e6366eeea0be427d490fdc200244f8e4d7aa3bd81029dc1b160"],
 ["official","d392341c9f9b15cef158bac0b339345a934ddbd8",998707,"0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283"],
 ["exporter","c89380bda834ac4ea01b81a28ca712642d964e1d",12210,"e2e16c04f72d9cfd3612c4bc36c6f2d3ce3bfb9cb1402c0a354f11cebe64b9a7"]];
 for(const[n,g,b,s]of pins){const p=H.pin(i[n].body);check(n+"_identity",i[n].sha===g&&p.git_blob===g&&p.bytes===b&&p.sha256===s,p)}
 const h=i.helper.body,c=i.common.body,e=i.exporter.body,m=JSON.parse(i.official.body);
 const original=h.replace("import native_common as common","import common").replace("from native_common import require, identity, unique_json, atomic_json, safe_member","from common import require, identity, unique_json, atomic_json, safe_member");
 check("adapter_exact_inverse",H.pin(original).git_blob==="d5fdc2f2cbf646faf35b79fbaba9f409d6bb45c4",H.pin(original));
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const canonical=JSON.stringify(canon(m)).replace(/[\u007f-\uffff]/g,ch=>"\\u"+ch.charCodeAt(0).toString(16).padStart(4,"0"));
 check("official_semantic_identity",H.pin(canonical).sha256==="7252991ee8d094c81d794a07b8f5e2aa6cc83f795416d84df1ef306f4e0bdb12",H.pin(canonical));
 const rows=new Map(m.files.map(x=>[x.path,x]));
 check("official_inventory_count",rows.size===4617&&m.files.length===4617&&m.files.filter(x=>x.type==="file").length===4605&&m.files.filter(x=>x.type==="symlink").length===12);
 const safe=s=>typeof s==="string"&&s&&!s.startsWith("/")&&!s.includes("\\")&&!/[\x00-\x1f\x7f]/.test(s)&&s.split("/").every(x=>x&&x!=="."&&x!==".."&&x!==".git"&&!x.startsWith("P196"));
 check("official_paths_safe",m.files.every(x=>safe(x.path)));
 check("official_regular_metadata",m.files.filter(x=>x.type==="file").every(x=>Number.isSafeInteger(x.bytes)&&x.bytes>=0&&x.bytes<=8*1024**3&&Number.isInteger(x.mode)&&x.mode>=0&&x.mode<=511&&/^[a-f0-9]{64}$/.test(x.sha256)));
 const links=[];
 for(const r of m.files.filter(x=>x.type==="symlink")){
  let cur=r.path;const chain=[];let ok=true;
  while(rows.get(cur)?.type==="symlink"&&!chain.includes(cur)&&chain.length<=12){
   chain.push(cur);const target=rows.get(cur).target;
   if(target.startsWith("/")||target.includes("\\")||/[\x00-\x1f\x7f]/.test(target)){ok=false;break}
   const ps=cur.split("/").slice(0,-1);for(const p of target.split("/")){if(p===""||p===".")continue;if(p===".."){if(!ps.length){ok=false;break}ps.pop()}else ps.push(p)}cur=ps.join("/");
  }
  links.push({path:r.path,target:r.target,chain,terminal:cur,valid:ok&&safe(cur)&&rows.get(cur)?.type==="file"});
 }
 check("all_official_symlinks_resolve_inside",links.length===12&&links.every(x=>x.valid),links);
 const lean=rows.get("bin/lean");check("lean_exact_pin",lean.bytes===8880&&lean.mode===493&&lean.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&m.pinned_executables["bin/lean"]===lean.sha256,lean);
 const has=(s,terms)=>terms.every(t=>s.includes(t));
 check("fixed_artifact_and_timing",has(h,["ARTIFACT_ID = 17786433755","RUN_ID = 51633588102","ZIP_BYTES = 563141676"])&&h.includes("5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8")&&h.includes("self.deadline = min(deadline, now + 1200 * 10**9)"));
 check("token_removed_on_redirect",has(h,["class NoRedirect","headers = common_headers","redirects < 5","urllib.request.ProxyHandler({})","cross_origin_authorization_forwarded"]));
 check("archive_scope_and_hash_contract",has(h,['len(entries) == 3 and {r.filename for r in entries} == set(expected)','seen == set(exported)','got = _consume_file(stream, member.size, row["sha256"], None, budget)','set(tool_rows) == set(official_rows)','row.get("source_target") == official["target"] and row["target"] == expected_flat','decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail'])&&!/extractall\s*\(/.test(h));
 check("no_binary_execution_in_helper",!/subprocess|os\.system|execve|Popen/.test(h)&&has(h,['"runtime_binary_executions": 0','"P196_paths_restored": 0','"checker_builds": 0']));
 check("supervisor_actual_limits_and_queries",has(c,['"memory_bytes": 8 * 1024**3','"cpu_seconds": 1200','os.setsid()','os.wait4(proc.pid, os.WNOHANG)','observed == expected','set(values) <= ALLOWED_AXIOMS','row["protected_after"] == before','FAILED_ACTUAL_STAGE']));
 check("direct_restoration_integration_required",563141676>512*1024**2&&c.includes('"tooling_file_bytes": 512 * 1024**2')&&h.includes("def restore(packet, work, evidence, deadline):"),{zip_bytes:563141676,subprocess_file_limit:512*1024**2,requirement:"Call restore directly with bounded monotonic deadline, not as a tooling Supervisor subprocess."});
 return {schema:"p196-root-distinct-runtime-source-check-v1",checks,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,qualification:"JavaScript immutable-source and metadata checks; no Python, acquisition, restoration, Lean or kernel execution."};
}
