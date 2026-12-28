return function verify(H,A,B,C){
 const checks=[];const c=(name,pass)=>checks.push({name,pass:!!pass});const pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const tp="source-tests/test_final11_fresh_scope.py",mp="core/source-manifest.json",old='C.Stop("owned rejected admission")',replacement='RuntimeError("owned rejected admission")';
 c("complete current leaf domain unchanged",JSON.stringify(Object.keys(A))===JSON.stringify(Object.keys(B)));
 for(const p of Object.keys(B)){c("before whole "+p,pin(H.pin(A[p].raw),A[p].identity));c("after whole "+p,pin(H.pin(B[p].raw),B[p].identity));if(p!==tp&&p!==mp)c("unchanged whole "+p,A[p].raw===B[p].raw);}
 c("one original exception site",A[tp].raw.split(old).length===2);
 c("one exact replacement",B[tp].raw===A[tp].raw.replace(old,replacement));
 c("no nonexistent core Stop use",!B[tp].raw.includes("C.Stop")&&!B["core/controls/final11.py"].raw.includes("Stop"));
 c("actual need exception retained",B["core/controls/final11.py"].raw.includes("def need(value, message):\n    if not value:\n        raise RuntimeError(message)\n"));
 c("rejection fixture accepts RuntimeError",B[tp].raw.includes("with self.assertRaises((RuntimeError, ValueError, KeyError, TypeError)):"));
 c("mock constructs actual builtin exception",B[tp].raw.includes('mock.patch.object(C, "validate_composition", side_effect=RuntimeError("owned rejected admission"))'));
 const methods=t=>{const starts=[...t.matchAll(/^    def (test_\w+)\(/gm)];return Object.fromEntries(starts.map((m,i)=>[m[1],t.slice(m.index,starts[i+1]?.index??t.length)]));};
 const am=methods(A[tp].raw),bm=methods(B[tp].raw);
 c("all fourteen methods retained",Object.keys(am).length===14&&JSON.stringify(Object.keys(am))===JSON.stringify(Object.keys(bm)));
 for(const name of Object.keys(am))c("method "+name,name.startsWith("test_12_")?bm[name]===am[name].replace(old,replacement):bm[name]===am[name]);
 const expected=JSON.parse(A[mp].raw),actual=JSON.parse(B[mp].raw);Object.assign(expected.source_only_fixtures,B[tp].identity);
 c("manifest only selected fixture triple",JSON.stringify(expected)===JSON.stringify(actual));
 c("fixture remains unexecuted",actual.source_only_fixtures.methods===14&&actual.source_only_fixtures.actual_execution===null);
 c("two whole pairs four spans",C.pairs.length===2&&C.pairs.reduce((n,p)=>n+p.forward.length,0)===4&&C.pairs.reduce((n,p)=>n+p.inverse.length,0)===4);
 for(const p of C.pairs){c("pair full before "+p.name,p.before.complete_utf8===A[p.name].raw&&pin(H.pin(p.before.complete_utf8),p.before.identity));c("pair full after "+p.name,p.after.complete_utf8===B[p.name].raw&&pin(H.pin(p.after.complete_utf8),p.after.identity));
 for(const [label,ss,start,finish]of [["forward",p.forward,p.before,p.after],["inverse",p.inverse,p.after,p.before]]){let s=start.complete_utf8;for(let i=0;i<ss.length;i++){const e=ss[i];c(label+" stage before "+p.name+" "+i,pin(H.pin(s),e.before));c(label+" exact preimage "+p.name+" "+i,s.slice(e.offset_utf16,e.offset_utf16+e.preimage.length)===e.preimage);s=s.slice(0,e.offset_utf16)+e.replacement+s.slice(e.offset_utf16+e.preimage.length);c(label+" stage after "+p.name+" "+i,pin(H.pin(s),e.after));}c(label+" whole result "+p.name,s===finish.complete_utf8&&pin(H.pin(s),finish.identity));}}
 return{checks,total:checks.length,failures:checks.filter(x=>!x.pass),actual_Python:0,actual_native:0,qualification:"Static whole-source and exact fixture-shape checks only; no Python suite was executed."};
};