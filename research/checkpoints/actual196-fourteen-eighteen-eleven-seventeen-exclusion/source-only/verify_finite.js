function run(input) {
 const inverse=(function(p){
 const ng=(xs,x,y)=>{if(xs.length===0)return[[]];const[v,...tail]=xs,out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(Math.floor((a+z)/10)===y&&v===(a+x)%10+(a+z)%10)for(const s of ng(tail,Math.floor((a+x)/10),z))out.push([a,...s]);return out;};
 const gt=(xs,prev,x,y)=>{if(xs.length===0)return[0,1].some(z=>Math.floor((prev+z)/10)===y)?[[]]:[];const[v,...tail]=xs,out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(Math.floor((prev+z)/10)===y&&v===(a+x)%10+(prev+z)%10)for(const s of gt(tail,a,Math.floor((a+x)/10),z))out.push([a,...s]);return out;};
 const n=ng(p,0,0).filter(s=>(s[0]||0)>0),v=p[0];let g=[];if(p.length&&v>0&&v<=10){const a=v<=9?v+9:9;g=gt(p.slice(1),a,Math.floor(a/10),1).map(s=>[a,...s]);}return{nongrowing:n,growing:g,all:n.concat(g)};});
 const checks=[];
 for(const row of input.proof_cells)checks.push({name:"proof:"+JSON.stringify(row.target),pass:JSON.stringify(inverse(row.target).all)===JSON.stringify(row.expected)});
 for(const row of input.exploratory_cells)checks.push({name:"exploration:"+JSON.stringify(row.target),pass:JSON.stringify(inverse(row.target).all)===JSON.stringify(row.predecessors)});
 checks.push({name:"four-column-pattern-is-not-dead",pass:inverse([1,9,16,8]).all.length===6});
 return {status:"COMPUTATIONAL_SOURCE_CHECK_NOT_LEAN_VERIFICATION",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
}
