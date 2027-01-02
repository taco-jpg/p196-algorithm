function rootCheckNineGrammar(I,H) {
 const G=I.graph,checks=[],C=(label,ok)=>checks.push({label,passed:!!ok});
 const ns="P196.OriginalCountObserver.NineOutputPortGrammar",src=I.source.text,drv=I.driver.text;
 C("source hash",H(src).git_blob===I.source.identity.git_blob);
 C("driver hash",H(drv).git_blob===I.driver.identity.git_blob);
 const directs=Array.from(src.matchAll(/^#print axioms (\S+)$/gm),x=>x[1]);
 const imports=Array.from(drv.matchAll(/^#print axioms (\S+)$/gm),x=>x[1]);
 C("9 inline and 9 imported audits",directs.length===9&&imports.length===9);
 C("matching complete theorem names",directs.every((x,i)=>imports[i]===ns+"Audit.checked_"+x));
 C("19 complete imported type assertions",Array.from(drv.matchAll(/^(?:example|theorem) /gm)).length===19);
 C("no forbidden proof declarations",!/\b(sorry|admit|native_decide)\b|^\s*(?:opaque|axiom)\s/m.test(src));
 const adj=Array.from({length:44},()=>[]);for(const e of G.edges)adj[e.from].push(e.to);
 const distances=adj.map((_,i)=>{const d=Array(44).fill(Infinity),q=[i];d[i]=0;for(let z=0;z<q.length;z++){const x=q[z];for(const y of adj[x])if(!Number.isFinite(d[y])){d[y]=d[x]+1;q.push(y);}}return d;});
 const classes=[],done=new Set();for(let i=0;i<44;i++){if(done.has(i))continue;const cls=[];for(let j=0;j<44;j++)if(Number.isFinite(distances[i][j])&&Number.isFinite(distances[j][i])){cls.push(j);done.add(j);}classes.push(cls);}
 C("independently computed eight SCCs",classes.length===8);
 C("stored component equals exact mutual reachability",G.component.every((x,i)=>G.component.every((y,j)=>(x===y)===(Number.isFinite(distances[i][j])&&Number.isFinite(distances[j][i])))));
 C("all edges stay in one exact component",G.edges.every(e=>G.component[e.from]===G.component[e.to]));
 C("component pair distances <=7",distances.every((ds,i)=>ds.every((n,j)=>G.component[i]!==G.component[j]||n<=7)));
 C("every port has positive cycle <=8",adj.every((ys,i)=>ys.some(j=>Number.isFinite(distances[j][i])&&distances[j][i]+1<=8)));
 const noFinish=distances.flatMap((ds,i)=>ds.some((n,j)=>Number.isFinite(n)&&G.finish[j].length)?[]:[i]);
 C("only exceptional ports14/33 have no reachable finish",JSON.stringify(noFinish)===JSON.stringify([14,33]));
 C("no immediate actual finish in components6/7",G.finish.every((r,i)=>r.length===0||G.component[i]<6));
 C("all six lower components possess actual finish",Array.from({length:6},(_,c)=>G.finish.some((r,i)=>r.length&&G.component[i]===c)).every(Boolean));
 for(const [sha,o]of Object.entries(I.owners.complete_texts))C("complete owner "+sha,H(o.text).git_blob===sha);
 const delta=I.delta;let fixed=I.old_source.text;for(const op of [...delta.spans].sort((a,b)=>b.offset-a.offset)){C("preventive span "+op.offset,fixed.slice(op.offset,op.offset+op.before.length)===op.before);fixed=fixed.slice(0,op.offset)+op.after+fixed.slice(op.offset+op.before.length);}C("only selected preventive corrections",fixed===src);
 return {schema:"P196_NINE_GRAMMAR_DISTINCT_ROOT_CHECKS_V1",status:"STATIC_AND_FINITE_REVIEW_ONLY_NATIVE_PENDING",checks,failed:checks.filter(x=>!x.passed).length,independent_SCCs:classes,sizes:classes.map(x=>x.length),no_reachable_finish:noFinish,all_time_claim:false};
}
