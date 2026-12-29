function inspectActualSeparation(source, fixtureRows) {
 const take=name=>{const m=source.match(new RegExp("private def "+name+" : List Nat := \\[([\\s\\S]*?)\\]"));if(!m)throw Error("Missing "+name);return (m[1].match(/\d+/g)||[]).map(BigInt);};
 const trace=take("traceValues"),fixture=take("fixtureValues"),reverse=n=>BigInt(n.toString().split("").reverse().join(""));
 if(trace.length!==109||fixture.length!==10||trace[0]!==196n)throw Error("Dimensions");
 if(JSON.stringify(fixture.map(String))!==JSON.stringify(fixtureRows.map(r=>r.n)))throw Error("Fixture mismatch");
 const edges=[];for(let i=0;i<108;i++){if(trace[i]+reverse(trace[i])!==trace[i+1])throw Error("Edge "+i);edges.push({index:i,source:trace[i].toString(),target:trace[i+1].toString(),match:true});}
 const final=trace[108],expected=72330202862429975735485955958452668991327820213217n;if(final!==expected)throw Error("Final value");
 for(let i=0;i<10;i++){if(fixture[i]>=final)throw Error("Upper bound "+i);for(let k=0;k<109;k++)if(fixture[i]===trace[k])throw Error("Finite separation "+i+" "+k);}
 return {status:"JAVASCRIPT_CLOSED_DATA_CHECK_NOT_LEAN_COMPILATION",trace_values:trace.map(String),trace_length:109,edges,fixture_values:fixture.map(String),finite_separations:1090,all_fixtures_strictly_below_age108:true,actual_age108:final.toString(),largest_fixture:fixture.reduce((a,b)=>a>b?a:b).toString(),native_invocations:0};
}