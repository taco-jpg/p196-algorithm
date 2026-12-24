function classifyOuterTwoFourTight(dict,three){
 const div=x=>Math.floor(x/10),enc=(a,p,f,t)=>(((a-1)*19+p)*19+f)*19+t,dec=i=>[Math.floor(i/6859)+1,Math.floor(i/361)%19,Math.floor(i/19)%19,i%19];
 const H=(a,p,f,t)=>2*dict.rows[dict.matrices[dict.slices[dict.outer_ids[a-1]][p]][f]][t],reports=[];
 for(const [componentId,comp]of three.cyclic.entries()){
 const list=comp.members,index=new Map(list.map((v,i)=>[v,i])),N=361*list.length,adj=new Int32Array(4*N).fill(-1),indegree=new Int32Array(N);let edges=0;
 for(let j=0;j<list.length;j++){
 const [a,p,f,t]=dec(list[j]),oldH=H(a,p,f,t);
 for(let b=0;b<19;b++)for(let v=0;v<19;v++)for(let c=0;c<2;c++)for(let u=0;u<2;u++){
 const d=div(b+c),g=div(a+d),aa=g===0?2*a+d:a%10+1,bb=g===0?(b+div(a))%10+(b+c)%10:(b+div(a))%10+(a+d)%10;
 const e=div(v+u),ct=div(t+e),cf=div(f+ct),entry=div(p+cf),rt=div(f+div(p)),rv=div(t+rt),er=2*(1-g)*entry+g;
 let pp,ff,tt,vv;
 if(g===0&&entry===1){pp=1;ff=(p+cf)%10+p%10;tt=(f+ct)%10+(f+div(p))%10;vv=(t+e)%10+(t+rt)%10;}
 else if(g===0){pp=(p+cf)%10+p%10;ff=(f+ct)%10+(f+div(p))%10;tt=(t+e)%10+(t+rt)%10;vv=(v+u)%10+(v+rv)%10;}
 else{pp=p%10+entry;ff=(p+cf)%10+(f+div(p))%10;tt=(f+ct)%10+(t+rt)%10;vv=(t+e)%10+(v+rv)%10;}
 const tr=enc(aa,pp,ff,tt);if(!index.has(tr)||oldH+7*g!==3*er+H(aa,pp,ff,tt))continue;
 const from=361*j+19*b+v,to=361*index.get(tr)+19*bb+vv;adj[4*from+2*c+u]=to;indegree[to]++;edges++;
 }
 }
 const queue=[];for(let i=0;i<N;i++)if(indegree[i]===0)queue.push(i);for(let k=0;k<queue.length;k++)for(let c=0;c<4;c++){const y=adj[4*queue[k]+c];if(y>=0&&--indegree[y]===0)queue.push(y);}
 const report={componentId,states:N,tight_edges:edges,remaining:N-queue.length,acyclic:queue.length===N};
 if(report.acyclic){
 const rank=new Uint32Array(N);let max=0;for(let k=queue.length-1;k>=0;k--){const x=queue[k];for(let c=0;c<4;c++){const y=adj[4*x+c];if(y>=0)rank[x]=Math.max(rank[x],rank[y]+1);}max=Math.max(max,rank[x]);}
 const runs=[];for(const v of rank){if(runs.length&&runs[runs.length-1][0]===v)runs[runs.length-1][1]++;else runs.push([v,1]);}report.maximum_rank=max;report.rank_runs=runs;
 }else{
 const color=new Uint8Array(N),parent=new Int32Array(N).fill(-1),pc=new Uint8Array(N);let cycle=null;
 const decode=x=>[...dec(list[Math.floor(x/361)]),Math.floor(x%361/19),x%19];
 for(let s=0;s<N&&!cycle;s++)if(indegree[s]>0&&!color[s]){color[s]=1;const stack=[[s,0]];
 while(stack.length&&!cycle){const frame=stack[stack.length-1],x=frame[0];if(frame[1]===4){color[x]=2;stack.pop();continue;}const c=frame[1]++,y=adj[4*x+c];if(y<0||indegree[y]===0)continue;
 if(color[y]===0){color[y]=1;parent[y]=x;pc[y]=c;stack.push([y,0]);}
 else if(color[y]===1){const back=[[x,c,y]];let z=x;while(z!==y){back.push([parent[z],pc[z],z]);z=parent[z];}cycle=back.reverse().map(([from,control,to])=>({source:decode(from),outer_second_inlet:Math.floor(control/2),front_fifth_inlet:control%2,target:decode(to)}));}
 }}
 if(!cycle)throw Error("missing cycle");report.cycle=cycle;report.cycle_length=cycle.length;
 }
 reports.push(report);
 }
 return {status:"EXACT COMPUTATION; finite Lean certificate pending",state_order:["outer_first","front_near","front_second","front_third","outer_second","front_fourth"],projection:"OuterTwoNext coupled to FrontFourStep with both controls computed from retained neighbors",table_sha256:three.table_sha256,reports};
}

if (typeof module !== "undefined") module.exports={classifyOuterTwoFourTight};
if (typeof require !== "undefined" && require.main===module) {
 const fs=require("fs"),path=require("path");
 const dict=JSON.parse(fs.readFileSync(path.join(__dirname,"front_three_exact_potential_dictionary.json"),"utf8"));
 const three=JSON.parse(fs.readFileSync(path.join(__dirname,"front_three_tight_scc.json"),"utf8"));
 const result=classifyOuterTwoFourTight(dict,three);
 fs.writeFileSync(path.join(__dirname,"outer_two_four_tight.json"),JSON.stringify(result)+"\n");
 console.log(JSON.stringify({reports:result.reports.map(({cycle,rank,rank_runs,...rest})=>rest)}));
}
