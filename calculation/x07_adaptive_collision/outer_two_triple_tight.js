function classifyOuterTwoTripleTight(dict,three){
 const enc=(a,p,f,t)=>(((a-1)*19+p)*19+f)*19+t,dec=i=>[Math.floor(i/6859)+1,Math.floor(i/361)%19,Math.floor(i/19)%19,i%19],div=x=>Math.floor(x/10);
 const H=(a,p,f,t)=>2*dict.rows[dict.matrices[dict.slices[dict.outer_ids[a-1]][p]][f]][t],reports=[];
 for(const [componentId,comp]of three.cyclic.entries()){
 const list=comp.members,index=new Map(list.map((v,i)=>[v,i])),N=19*list.length,adj=new Int32Array(4*N).fill(-1),indegree=new Int32Array(N);let edges=0;
 for(let j=0;j<list.length;j++){
 const [a,p,f,t]=dec(list[j]),oldH=H(a,p,f,t);
 for(let b=0;b<19;b++)for(let c=0;c<2;c++)for(let u=0;u<2;u++){
 const d=div(b+c),g=div(a+d),aa=g===0?2*a+d:a%10+1,bb=g===0?(b+div(a))%10+(b+c)%10:(b+div(a))%10+(a+d)%10,e=div(t+u),cf=div(f+e),entry=div(p+cf),rt=div(f+div(p)),er=2*(1-g)*entry+g;
 let pp,ff,tt;if(g===0&&entry===1){pp=1;ff=(p+cf)%10+p%10;tt=(f+e)%10+(f+div(p))%10;}else if(g===0){pp=(p+cf)%10+p%10;ff=(f+e)%10+(f+div(p))%10;tt=(t+u)%10+(t+rt)%10;}else{pp=p%10+entry;ff=(p+cf)%10+(f+div(p))%10;tt=(f+e)%10+(t+rt)%10;}
 const tr=enc(aa,pp,ff,tt);if(!index.has(tr)||oldH+7*g!==3*er+H(aa,pp,ff,tt))continue;
 const from=19*j+b,to=19*index.get(tr)+bb;adj[4*from+2*c+u]=to;indegree[to]++;edges++;
 }
 }
 const queue=[];for(let i=0;i<N;i++)if(indegree[i]===0)queue.push(i);for(let k=0;k<queue.length;k++)for(let c=0;c<4;c++){const y=adj[4*queue[k]+c];if(y>=0&&--indegree[y]===0)queue.push(y);}
 const report={componentId,states:N,tight_edges:edges,remaining:N-queue.length,acyclic:queue.length===N};
 if(report.acyclic){const rank=new Uint32Array(N);for(let k=queue.length-1;k>=0;k--){const x=queue[k];for(let c=0;c<4;c++){const y=adj[4*x+c];if(y>=0)rank[x]=Math.max(rank[x],rank[y]+1);}}report.maximum_rank=Math.max(...rank);report.rank=Array.from(rank);}
 else{
 const color=new Uint8Array(N),parent=new Int32Array(N).fill(-1),pc=new Uint8Array(N);let cycle=null;
 for(let s=0;s<N&&!cycle;s++)if(indegree[s]>0&&!color[s]){
 color[s]=1;const stack=[[s,0]];while(stack.length&&!cycle){const frame=stack[stack.length-1],x=frame[0];if(frame[1]===4){color[x]=2;stack.pop();continue;}const c=frame[1]++,y=adj[4*x+c];if(y<0||indegree[y]===0)continue;if(color[y]===0){color[y]=1;parent[y]=x;pc[y]=c;stack.push([y,0]);}else if(color[y]===1){const back=[[x,c,y]];let z=x;while(z!==y){back.push([parent[z],pc[z],z]);z=parent[z];}cycle=back.reverse().map(([from,control,to])=>({source:[...dec(list[Math.floor(from/19)]),from%19],outer_second_inlet:Math.floor(control/2),front_third_inlet:control%2,target:[...dec(list[Math.floor(to/19)]),to%19]}));}}}
 report.cycle=cycle;report.cycle_length=cycle.length;
 }
 reports.push(report);
 }
 return {status:"EXACT COMPUTATION; Lean cycle/physical consumer pending",model:"Existing actual outerTwoNext coupled to FrontTripleStep; fifth tuple coordinate is global second outer coefficient, not a fourth gap-front coefficient.",source_outer_two_sha256:"999414118b7ed0c7fc45a61e72eeb5b23879e43f8b49843fbe730aba72b3c2df",table_sha256:three.table_sha256,reports};
}

if (typeof module !== "undefined") module.exports={classifyOuterTwoTripleTight};
if (typeof require !== "undefined" && require.main===module) {
 const fs=require("fs"),path=require("path");
 const dict=JSON.parse(fs.readFileSync(path.join(__dirname,"front_three_exact_potential_dictionary.json"),"utf8"));
 const three=JSON.parse(fs.readFileSync(path.join(__dirname,"front_three_tight_scc.json"),"utf8"));
 const result=classifyOuterTwoTripleTight(dict,three);
 fs.writeFileSync(path.join(__dirname,"outer_two_triple_tight.json"),JSON.stringify(result)+"\n");
 console.log(JSON.stringify({reports:result.reports.map(({cycle,rank,rank_runs,...rest})=>rest)}));
}
