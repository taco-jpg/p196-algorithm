function ancestryFiveAdvance(states,out,rg,qg,index,fixed={},last=false){
 const clocks=[rg,qg,0,1,0],even=[rg+qg===1,qg===1,false,false],found=new Map();
 for(const e of states){const s=e.state,ports=[],cols=[];
 function layer(k,x){if(x>18||(fixed[k]!==undefined&&x!==fixed[k]))return;
 const l=s[5+2*k],h=s[6+2*k];
 for(let nh=0;nh<=1;nh++){if(h!==Math.floor((x+nh)/10))continue;
 const nl=Math.floor((x+l)/10),prev=k===0?s[0]:k===1?s[1]:s[2];
 const y=clocks[k]?(x+l)%10+(index===0?1:(prev+h)%10):(x+l)%10+(x+nh)%10;
 ports[2*k]=nl;ports[2*k+1]=nh;cols[k]=x;
 if(k<4){layer(k+1,y);continue;}if(y!==out)continue;
 const n=[even[0]?cols[0]:0,qg?cols[1]:0,cols[3],even[0]?s[5]:0,qg?s[7]:0,...ports];
 if(last){let ok=ports[8]===ports[9];
 for(let a=0;a<4;a++)if(even[a]){const pv=a===0?s[0]:s[1],pl=a===0?s[3]:s[4];ok=ok&&cols[a]===pv&&s[5+2*a]===s[6+2*a]&&ports[2*a+1]===pl;}else ok=ok&&cols[a]%2===0&&ports[2*a]===s[6+2*a]&&ports[2*a+1]===s[5+2*a];
 if(!ok)continue;}
 const key=n.join(",");if(!found.has(key))found.set(key,{state:n,path:[...e.path,cols[0]]});
 }}for(let x=index===0?1:0;x<=18;x++)layer(0,x);}
 return [...found.values()];
}
function ancestryFiveExplore(rg,qg,j){
 const clocks=[rg,qg,0,1,0];let states=[{state:[0,0,0,0,0,...clocks.flatMap(c=>[0,c])],path:[]}],counts=[];
 for(let i=0;i<=j+6;i++){const out=i<j?(i===2?10:9):[4,17,16,5,9,13,2][i-j];
 let fixed=i===0?{1:qg?15:3,2:6,3:13,4:4}:i===1?{2:12,3:5,4:9}:i===2?{2:14,3:9,4:15}:i===3?{2:9,3:9,4:9}:{};
 if(!qg&&i===1)fixed[1]=6;if(!qg&&i===2)fixed[1]=7;
 states=ancestryFiveAdvance(states,out,rg,qg,i,fixed,i===j+6);counts.push(states.length);if(states.length>100000)throw Error("statecap");
 }return{rg,qg,j,counts,states};
}
console.log(JSON.stringify([ancestryFiveExplore(1,0,17),ancestryFiveExplore(0,1,17),ancestryFiveExplore(0,0,17)],null,2));
