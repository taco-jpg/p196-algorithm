function reviewFixtureDelta(old,cur,inv,controller,manifest,H) {
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const equalPin=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 add("original full identity",equalPin(H.pin(old.text),inv.baseline));
 add("current full identity",equalPin(H.pin(cur.text),inv.current));
 add("controller full identity",equalPin(H.pin(controller.text),inv.controller));
 let f=old.text,b=cur.text;
 for(const r of inv.regions.slice().sort((x,y)=>y.original_start-x.original_start)){
  add("original region "+r.name,f.slice(r.original_start,r.original_start+r.before.length)===r.before);
  add("before region pin "+r.name,equalPin(H.pin(r.before),r.before_pin));
  add("after region pin "+r.name,equalPin(H.pin(r.after),r.after_pin));
  f=f.slice(0,r.original_start)+r.after+f.slice(r.original_start+r.before.length);
 }
 for(const r of inv.regions.slice().sort((x,y)=>y.current_start-x.current_start)){
  add("current region "+r.name,b.slice(r.current_start,r.current_start+r.after.length)===r.after);
  b=b.slice(0,r.current_start)+r.before+b.slice(r.current_start+r.after.length);
 }
 add("whole forward inverse",f===cur.text);add("whole reverse inverse",b===old.text);
 const cases=t=>{const ms=[...t.matchAll(/^    def (test_[0-9]+_[A-Za-z0-9_]+)\(self\):/gm)];return ms.map((m,i)=>({name:m[1],body:t.slice(m.index,i+1<ms.length?ms[i+1].index:t.indexOf("\nif __name__",m.index)<0?t.length:t.indexOf("\nif __name__",m.index))}));};
 const oc=cases(old.text),nc=cases(cur.text);
 add("37 exact case IDs",oc.length===37&&nc.length===37&&JSON.stringify(oc.map(x=>x.name))===JSON.stringify(nc.map(x=>x.name)));
 add("declared case ID list",JSON.stringify(nc.map(x=>x.name))===JSON.stringify(inv.case_ids));
 for(let i=0;i<37;i++)add("case "+(i+1)+(i===9||i===35?" changed":" unchanged"),i===9||i===35?oc[i].body!==nc[i].body:oc[i].body===nc[i].body);
 const c10=inv.regions[0],c36=inv.regions[1].after;
 add("case10 only2 status replacements",c10.before.replace('"NOT_INVOKED"','"OFFICIAL_COMPILE_FAILED"').replace('"NOT_INVOKED"','"BLOCKED_BY_FAILED_SUBJECT"')===c10.after);
 add("manifest exact2 statuses",JSON.stringify(manifest.subjects.map(x=>x.prior_status))==='["OFFICIAL_COMPILE_FAILED","BLOCKED_BY_FAILED_SUBJECT"]');
 const begin=c36.indexOf("prior_changes = ("),end=c36.indexOf(")\n",begin);
 const names=[...c36.slice(begin,end).matchAll(/"([a-z0-9_]+)"/g)].map(x=>x[1]);
 add("39 distinct prior semantic mutations",names.length===39&&new Set(names).size===39);
 for(const n of names)add("explicit prior variant "+n,c36.includes('change == "'+n+'"')||n==="publication_canonical");
 add("actual direct prior authenticator",c36.includes("prior_rows = C.authenticate_prior_head13_attempt(manifest, history, prior_head13)"));
 add("actual four-argument positive history",c36.includes("C.authenticate_subject_history(manifest, history, original, prior_head13)"));
 add("actual four-argument negative history",c36.includes("C.authenticate_subject_history(bm, bh, bo, prior_head13)"));
 add("39 direct rejections",c36.includes("self.subTest(prior_head13=change), self.assertRaises(RuntimeError):\n                    C.authenticate_prior_head13_attempt(bm, bh, pm)"));
 add("39 wrapper rejections",c36.includes("self.subTest(prior_head13_via_history=change), self.assertRaises(RuntimeError):\n                    C.authenticate_subject_history(bm, bh, original, pm)"));
 add("real bool perturbations",c36.includes("saved[key] = not saved[key]"));
 for(const name of ["PRIOR_HEAD13_RESULT.json","PRIOR_HEAD13_AUTHENTICATION.json","PRIOR_HEAD13_DIAGNOSTICS.json","PRIOR_HEAD13_CUSTODY_HANDOFF.json","PRIOR_HEAD13_PUBLICATION.json"])add("exact prior file "+name,c36.includes('"'+name+'"')&&controller.text.includes('"'+name+'"'));
 add("prior raw identities before parse",c36.includes('C.verify_bytes(raw, expected, "fixture prior Head13 metadata " + filename)\n            prior_head13[filename] = C.strict_json(raw)'));
 for(const name of ["git_blob","api_json","bounded_gzip","decode_object","copy_original","read_foundation_tar","run_process","git_read","download_toolchain"])add("forbidden side effect mocked "+name,c36.includes('mock.patch.object(C, "'+name+'", side_effect=AssertionError('));
 add("urlopen mocked",c36.includes('mock.patch.object(C.urllib.request, "urlopen", side_effect=AssertionError('));
 add("Popen mocked",c36.includes('mock.patch.object(C.subprocess, "Popen", side_effect=AssertionError('));
 add("prior inputs immutable",c36.includes("before_prior_head13 = copy.deepcopy(prior_head13)")&&c36.endsWith("        self.assertEqual(prior_head13, before_prior_head13)\n\n"));
 add("synchronized semantic outcome mutations",c36.includes('if change in ("failed_returncode", "failed_object", "blocked_execution", "blocked_dependency"):')&&c36.includes('pa["failed_subjects"] = copy.deepcopy(rows[:1])')&&c36.includes('pa["blocked_subjects"] = copy.deepcopy(rows[1:])')&&c36.includes('pd["blocked"] = copy.deepcopy(rows[1:])'));
 add("one repair plus one first invocation",c36.includes('"planned_current_source_first_invocations": 1,')&&c36.includes('"planned_observed_failure_repair_invocations": 1,'));
 return {checks,prior_mutations:names,case_rows:nc.map((x,i)=>({name:x.name,current:H.pin(x.body),original:H.pin(oc[i].body),changed:x.body!==oc[i].body}))};
}