return function(H,raw){
 const S=JSON.parse(raw),R=Object.fromEntries(S.records.map(r=>[r.role,r])),rows=[];
 const ok=(name,b)=>{rows.push({name,pass:b===true});if(b!==true)throw Error(name);},pinSame=(a,b)=>a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256;
 for(const r of S.records)ok("whole/"+r.role,pinSame(H.pin(r.raw),r.identity));
 const p=JSON.parse(R["correspondence.json"].raw).pairs,helper=p.find(x=>x.role==="integrate_post14d.py"),tests=p.find(x=>x.role==="test_integrate_post14d.py");
 ok("helper-two-spans",helper.spans.length===2);
 ok("diagnostic-insert-location",helper.spans[0].before==="def main():\n"&&helper.spans[0].after.startsWith("DIAGNOSTIC_MESSAGE_BYTES = 4096\n")&&helper.spans[0].after.endsWith("def main():\n"));
 ok("handler-one-observer-field",helper.spans[1].after===helper.spans[1].before+'                "diagnostic": failure_diagnostic(exc),\n');
 let rebuilt=helper.before;
 for(const span of helper.spans){ok("unique-helper-anchor/"+span.offset_utf8,rebuilt.split(span.before).length===2);rebuilt=rebuilt.replace(span.before,span.after);}
 ok("whole-helper-forward",rebuilt===helper.after);
 for(const span of [...helper.spans].reverse()){ok("unique-helper-inverse/"+span.offset_utf8,rebuilt.split(span.after).length===2);rebuilt=rebuilt.replace(span.after,span.before);}
 ok("whole-helper-inverse",rebuilt===helper.before);
 ok("four-test-spans",tests.spans.length===4);
 const expectedAnchors=['"""Twelve owned, source-only tests; no repository, native, network or authority use."""',"import copy\n","import unittest\n",'if __name__ == "__main__":\n'];
 ok("test-edit-domain",tests.spans.every((x,i)=>x.before===expectedAnchors[i]));
 rebuilt=tests.before;for(const span of tests.spans){ok("test-anchor/"+span.offset_utf8,rebuilt.split(span.before).length===2);rebuilt=rebuilt.replace(span.before,span.after);}
 ok("whole-test-forward",rebuilt===tests.after);
 for(const span of [...tests.spans].reverse())rebuilt=rebuilt.replace(span.after,span.before);
 ok("whole-test-inverse",rebuilt===tests.before);
 const diagnostic=helper.spans[0].after.slice(helper.spans[0].after.indexOf("def failure_diagnostic("));
 ok("no-side-effects-in-diagnostic",!/\b(?:open|emit|print|subprocess|system|exec|eval|setitimer|install_limits)\s*\(/.test(diagnostic));
 ok("only-fixed-label-output",diagnostic.includes('result["code"] = prefix')&&!diagnostic.includes('result["code"] = message'));
 ok("error-message-byte-bound",diagnostic.includes('if len(raw) > DIAGNOSTIC_MESSAGE_BYTES:')&&diagnostic.includes('message.encode("utf-8", errors="strict")'));
 ok("no-arbitrary-formatting",!/\bstr\s*\(/.test(diagnostic)&&diagnostic.includes("type(arguments[0]) is not str"));
 ok("failure-remains-failure",helper.after.includes('"current_acceptance": None')&&helper.after.includes('"native_commands": 0')&&helper.after.includes('print(json.dumps(safe, sort_keys=True))\n        return 1'));
 ok("actual-handler-regression",tests.spans[3].after.includes('self.assertEqual(I.main(), 1)')&&tests.spans[3].after.includes('self.assertEqual(captured, retained)')&&tests.spans[3].after.includes('"COMPLETE_PIN_DIGEST", "PATH_ESCAPE"'));
 ok("inactive-source",S.actual_python===null&&S.actual_activation===null&&S.actual_failure_cause===null);
 return{schema:"p196.root879.post14d-diagnostic-independent-source-review.v1",status:"PASS_SOURCE_ONLY",source:H.pin(raw),conditions:rows.length,rows,actual_Python:null,actual_integration:null,native_acceptance:null};
};