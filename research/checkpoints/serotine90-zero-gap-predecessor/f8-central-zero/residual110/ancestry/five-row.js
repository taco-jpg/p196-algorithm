function fiveAdvance(states,out,rg,index,fixed={},last=false){
 const clocks=[rg?1:0,0,0,1,0],found=new Map();
 for(const entry of states){const s=entry.state,prevR=s[0],prevRL=s[1],prevB=s[2],newPorts=[],cols=[];
  function layer(k,x){
   if(x>18||(fixed[k]!==undefined&&x!==fixed[k]))return;
   const low=s[3+2*k],high=s[4+2*k];
   for(let nh=0;nh<=1;nh++){
    if(high!==Math.floor((x+nh)/10))continue;
    const nl=Math.floor((x+low)/10);
    const y=!clocks[k]?(x+low)%10+(x+nh)%10:(x+low)%10+(index===0?1:((k===0?prevR:prevB)+high)%10);
    newPorts[2*k]=nl;newPorts[2*k+1]=nh;cols[k]=x;
    if(k<4){layer(k+1,y);continue;}if(y!==out)continue;
    const n=[rg?cols[0]:0,rg?s[3]:0,cols[3],...newPorts];
    if(last){let ok=n[11]===n[12];
     for(let a=rg?1:0;a<=3;a++)ok=ok&&cols[a]%2===0&&n[3+2*a]===s[4+2*a]&&n[4+2*a]===s[3+2*a];
     if(rg)ok=ok&&cols[0]===prevR&&s[3]===s[4]&&n[4]===prevRL;
     if(!ok)continue;
    }
    const key=n.join(",");if(!found.has(key))found.set(key,{state:n,path:[...entry.path,cols[0]]});
   }
  }for(let x=index===0?1:0;x<=18;x++)layer(0,x);
 }return [...found.values()];
}
function fiveExplore(rg,j){
 let states=[{state:[0,0,0,0,rg?1:0,0,0,0,0,0,1,0,0],path:[]}],counts=[];
 for(let i=0;i<=j+6;i++){const out=i<j?(i===2?10:9):[4,17,16,5,9,13,2][i-j];
 const fixed=i===0?{1:3,2:6,3:13,4:4}:i===1?{1:6,2:12,3:5,4:9}:i===2?{1:7,2:14,3:9,4:15}:i===3?{3:9,4:9}:{};
 states=fiveAdvance(states,out,rg,i,fixed,i===j+6);counts.push(states.length);if(states.length>100000)throw Error("statecap");}
 return {rGrowing:rg,j,counts,states};
}
console.log(JSON.stringify([fiveExplore(false,17),fiveExplore(true,17)],null,2));
