const cells=(lo,hi)=>{const rows=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){const y=2*x+lo+b-10*(a+hi);if(a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y>=0&&y<=18)rows.push({x,lo,hi,y,a,b});}return rows;};
const p=cells(0,1),q=cells(1,0),r=cells(1,1),joined=[];
for(const rc of r)for(const qc of q)if(qc.x===rc.y)for(const pc of p)if(pc.x===qc.y)for(let c=0;c<=1;c++)for(let t=0;t<=1;t++)for(let z=0;z<=18;z++)for(let u=0;u<=1;u++){if(t!==Math.floor((z+u)/10))continue;const y=(z+c)%10+(8+9*c+t)%10;if(y!==rc.x)continue;joined.push({target_fifth:pc.y,P4:pc.x,Q4:qc.x,R4:rc.x,S4:z,c,t,u,P_cell:pc,Q_cell:qc,R_cell:rc});}
module.exports=joined;
