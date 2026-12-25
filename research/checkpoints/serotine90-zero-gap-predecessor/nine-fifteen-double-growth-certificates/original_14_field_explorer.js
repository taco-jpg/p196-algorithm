function bngFiveAdvance(states,out,rg,index,last=false){
 const clocks=[rg,1,0,0,0],found=new Map();
 for(const e of states){const s=e.state,ports=[],cols=[];
 function layer(k,x){if(x>18)return;if(index===0&&x!==[rg?9:5,10,1,2,4][k])return;if(index===1&&k===4&&x!==9)return;
 const lo=s[4+2*k],hi=s[5+2*k];
 for(let nh=0;nh<=1;nh++){if(hi!==Math.floor((x+nh)/10))continue;const nl=Math.floor((x+lo)/10);
 const prev=k===0?s[0]:s[1];
 const y=clocks[k]?(x+lo)%10+(index===0?1:(prev+hi)%10):(x+lo)%10+(x+nh)%10;
 ports[2*k]=nl;ports[2*k+1]=nh;cols[k]=x;
 if(k<4){layer(k+1,y);continue;}if(y!==out)continue;
 if(last){let ok=true;
 if(rg)ok=ok&&cols[0]===s[0]&&s[4]===s[5]&&ports[1]===s[2];else ok=ok&&cols[0]%2===0&&ports[0]===s[5]&&ports[1]===s[4];
 ok=ok&&cols[1]%2===0&&ports[2]===s[7]&&ports[3]===s[6];
 for(let z=2;z<5;z++)ok=ok&&ports[2*z]===ports[2*z+1];if(!ok)continue;
 }
 const n=[cols[0],cols[1],s[4],s[6],...ports],key=n.join(",");
 if(!found.has(key))found.set(key,{state:n,path:[...e.path,cols[0]]});
 }}for(let x=index===0?1:0;x<=18;x++)layer(0,x);}
 return [...found.values()];
}
function bngFiveExplore(rg,j){let states=[{state:[0,0,0,0,...[rg,1,0,0,0].flatMap(c=>[0,c])],path:[]}],counts=[];
 for(let i=0;i<=j+6;i++){let out=i<j?(i===2?10:9):[4,17,16,5,9,13,2][i-j];states=bngFiveAdvance(states,out,rg,i,i===j+6);counts.push(states.length);if(states.length>100000)throw Error("statecap");}return{rg,j,counts,states};}
