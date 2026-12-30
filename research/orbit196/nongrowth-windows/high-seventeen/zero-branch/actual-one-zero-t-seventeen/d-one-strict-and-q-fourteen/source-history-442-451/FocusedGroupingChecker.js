function checkActualD1Q14Grouping433(I,U){
 const get=r=>I.pool[I.roles[r]].body;
 const parse=Function(get("declaration_parser")+";return declaration;")();
 const raw=Function(get("raw_parser")+";return parseDH16Declaration;")();
 const L=Function(get("lexical")+";return q14ThreeLexical437;")()();
 const p=parse(get("source"),I.config.endpoint),ds=raw(get("d1_strict_source"),I.config.d1_endpoint);
 const marker="    v 11=9 → q 14=9 →\n    ";
 const top=L.split(p.result.slice(p.result.indexOf(marker)+marker.length),"∧");
 const returned=L.split(top[1],"→"),bundle=L.split(returned[4],"∧");
 const da=L.split(bundle[3],"→"),dr=L.split(da[1],"∧");
 const dprof=L.split(L.split(L.split(ds.result,"∧")[0],"∧")[1],"→")[4];
 const trans=s=>s.replace(/\(L\s*\+\s*4\)/g,"(N+1)").replace(/\(L\s*\+\s*3\)/g,"N").replace(/\bf\b/g,"ff").replace(/\bL\b/g,"W").replace(/\(i\s*\+\s*(\d+)\)/g,(_,n)=>String(10+Number(n))).replace(/\bi\s*\+\s*(\d+)/g,(_,n)=>String(10+Number(n))).replace(/\bi\b/g,"10");
 const left=L.norm(L.strip(dr[1])),right=L.norm(L.strip(trans(dprof)));
 const rec=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const checks=[{name:"whole_d1_profile",pass:left===right,normalization:"Remove only balanced outer grouping before whitespace normalization.",left:rec(left),right:rec(right)}];
 return {schema:"p196-actual13-d1-strict-q14-focused-grouping-check-v1",status:checks[0].pass?"PASS_FOCUSED_ONE_EXPECTATION":"FOCUSED_CHECK_FAILED",selected:I.selected,checks,failed:checks.filter(x=>!x.pass),check_count:1,whole_comparison_replayed:false,source_changed:false,operations:{native:0,ancestor_gate_replay:0,finite_search:0}};
}
