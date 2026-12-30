/* Distinct whole source/control review; Python tests remain mandatory CI. */
function review(I,H) {
 const checks=[]; const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pins={helper:"e26970437f7feab33f99929939d49633713da3f3",tests:"29ff99dd294a1b14a55f15fbb1bbc5e3b1ffcea4",selected:"24b9254971461ba20a6446fd76e9d3e10dab043e",baseline:"b8142d0fab78a89426f133b2e9103fde485c5d00"};
 for(const [key,pin] of Object.entries(pins)){
  const f=I.files[key],p=H.pin(f.body);
  ck(key+":whole-git",p.git_blob===pin);
  ck(key+":three-identity-fields",same(p,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}));
 }
 const S=I.files.selected.body,B=I.files.baseline.body,A=I.files.helper.body,T=I.files.tests.body;
 const bindingText=A.slice(A.indexOf("BINDINGS = {")+"BINDINGS = ".length,A.indexOf("\n\ndef require"));
 const bindings=JSON.parse(bindingText);
 const expectedGit=["32ed0088d1ad9b6c41724afc7d2d910a05147988","bdc81a81cc1dc592bf4e1d390e5c1326a6de2478","22eb73f5ac3a89f2f134d9a5d787140ebee5cfd2","102991f86d519a9d5d8b987397b113138926a2e4"];
 ck("four-frozen-bindings",Object.keys(bindings).length===4&&same(Object.values(bindings).map(x=>x.git_blob),expectedGit));
 ck("exact-four-original-inputs",same(Object.keys(I.originals),Object.keys(bindings)));
 for(const[name,p]of Object.entries(bindings)){
  const v=I.originals[name],actual=H.pin(v.body),id={bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};
  ck(name+":whole-original",same(actual,id));
  ck(name+":stored-original",same({bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob},id));
  ck(name+":original-header",v.body.split(/\r?\n/)[0]===p.first_line);
  const z=H.pin("!"+v.body.slice(1));
  ck(name+":same-length-mutated-identity-rejected",z.bytes===p.bytes&&z.sha256!==p.sha256&&z.git_blob!==p.git_blob);
  let rejected=false;try{JSON.parse(v.body);}catch{rejected=true;}
  ck(name+":original-not-json",rejected);
  ck(name+":exact-original-diagnostic",I.original_checkpoint_diagnostic.body.includes(name+":: structured-data parse error: Expecting value: line 1 column 1 (char 0)"));
 }
 ck("original-diagnostic-complete-pin",H.pin(I.original_checkpoint_diagnostic.body).git_blob==="8777757378e47dea004523067930e389c8ee5866");
 const parseErrors=I.original_checkpoint_diagnostic.body.split("\n").filter(x=>x.includes(":: structured-data parse error:"));
 ck("all-and-only-four-actual-parse-errors",parseErrors.length===4&&parseErrors.every(x=>Object.keys(bindings).some(n=>x.startsWith(n+"::"))));
 const delta=[
 ["    historical_empty_markers = []\n","    historical_empty_markers = []\n    historical_retained_texts = []\n"],
 ["    from audit_historical_empty_start_markers import inspect as inspect_empty_start_marker\n","    from audit_historical_empty_start_markers import inspect as inspect_empty_start_marker\n    from audit_retained_nonjson_text import inspect as inspect_retained_nonjson_text\n"],
 ["            empty_marker = inspect_empty_start_marker(name, root=ROOT)\n","            retained_text = inspect_retained_nonjson_text(name, root=ROOT)\n            if retained_text is not None:\n                historical_retained_texts.append(retained_text)\n                continue\n            empty_marker = inspect_empty_start_marker(name, root=ROOT)\n"],
 ['"historical_empty_markers": historical_empty_markers, "errors": structured_errors','"historical_empty_markers": historical_empty_markers, "historical_retained_texts": historical_retained_texts, "errors": structured_errors']
 ];
 let f=B,i=S;
 for(let n=0;n<delta.length;n++){const[a,b]=delta[n];ck("delta"+n+":one-old-anchor",f.split(a).length===2);f=f.replace(a,b);ck("delta"+n+":one-new-anchor",i.split(b).length===2);i=i.replace(b,a);}
 ck("whole-forward",f===S);ck("whole-inverse",i===B);ck("382-byte-addition",H.pin(S).bytes-H.pin(B).bytes===382);
 const contracts={
 "unknown-only-None":'    if name not in BINDINGS:\n        return None\n',
 "strict-root":'root = Path(root).resolve(strict=True)',
 "alias-and-symlink-rejected":'require(path.resolve() == path and not path.is_symlink(),',
 "regular-nonexecutable":'require(stat.S_ISREG(info.st_mode) and not (info.st_mode & 0o111),',
 "size-before-read":'require(info.st_size == binding["bytes"],',
 "bounded-read":'raw = handle.read(binding["bytes"] + 1)',
 "exact-three-fields":'require(identity(raw) == {k: binding[k] for k in ("bytes", "sha256", "git_blob")},',
 "strict-UTF8":'text = raw.decode("utf-8")',
 "exact-header":'require(text.splitlines()[0] == binding["first_line"],',
 "no-JSON-claim":'"parsed_as_json": False',
 "no-execution-claim":'"content_executed": False',
 "no-admission-claim":'"compiler_acceptance_claimed": False'
 };
 for(const[n,x]of Object.entries(contracts))ck(n,A.includes(x));
 ck("no-helper-swallowed-errors",!/^\s*(?:try:|except\b)/m.test(A));
 ck("no-content-execution-network",!/(?:\bexec\s*\(|\beval\s*\(|subprocess|urllib|requests|os\.system)/.test(A));
 ck("dispatch-inside-unchanged-fatal-boundary",S.includes('        try:\n            retained_text = inspect_retained_nonjson_text(name, root=ROOT)')&&S.includes('        except (ValueError, UnicodeError, OSError) as error:\n            structured_errors.append({"path": name, "line": line_number, "error": str(error)})'));
 const parser='            with (ROOT / name).open(encoding="utf-8") as handle:\n                if extension == ".json":\n                    json.load(handle)\n                else:\n                    for line_number, line in enumerate(handle, 1):\n                        if line.strip():\n                            json.loads(line)';
 ck("ordinary-json-jsonl-parser-literal",S.includes(parser)&&B.includes(parser));
 ck("failure-aggregation-literal",S.split("\n").filter(x=>/failures\s*=|failures\s*\+=|failure_count/.test(x)).join("\n").replace(', "historical_retained_texts": historical_retained_texts',"")===B.split("\n").filter(x=>/failures\s*=|failures\s*\+=|failure_count/.test(x)).join("\n"));
 const names=[...T.matchAll(/^    def (test_\w+)\(self\):/gm)].map(x=>x[1]);
 ck("six-specific-tests",same(names,["test_four_original_texts_are_verified_without_json_or_execution_claim","test_missing_original_is_an_error","test_same_length_changed_text_is_an_error","test_symlink_to_exact_original_is_rejected","test_executable_member_is_rejected","test_other_bad_json_stays_with_the_ordinary_parser"]));
 ck("real-original-fixtures-required",T.includes("shutil.copyfile(REPOSITORY / name, target)")&&!/skip|mock|patch\(/.test(T));
 ck("missing-negative",T.includes("with self.assertRaises(OSError):"));
 ck("identity-mode-alias-negative-count",(T.match(/with self\.assertRaises\(ValueError\):/g)||[]).length===3);
 ck("unknown-remains-None",T.includes("self.assertIsNone(audit.inspect(name, root=self.root))"));
 ck("unknown-parser-negatives",(T.match(/with self\.assertRaises\(json.JSONDecodeError\):/g)||[]).length===2);
 let syntax=false;try{new Function(I.originals[Object.keys(bindings)[0]].body);syntax=true;}catch{}
 ck("original-JS-syntax-only",syntax);
 return {schema:"p196.retained-nonjson.independent-peer.checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_REVIEW_PYTHON_PENDING":"FINDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,python_tests:"NOT_RUN_MANDATORY_CI",original_JS_execution:0,native:0,ref_actions:0};
}
return review;
