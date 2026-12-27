function checkElevenLiteral(data){
 let columns=0,rows=0;
 for(const name of["prefix","loop","suffix"]){const p=data[name];if(p.states.length!==p.outputs.length+1||p.inputs.length!==p.outputs.length)throw Error("path length");
  for(let i=0;i<p.outputs.length;i++){columns++;const input=p.inputs[i],s=p.states[i],t=p.states[i+1];if(input.length!==11||s.length!==11||t.length!==11)throw Error("eleven rows");
   for(let j=0;j<11;j++){rows++;const q=input[j],old=s[j],next=t[j],out=j===0?p.outputs[i]:input[j-1],want=[old[0],Math.floor((q+old[1])/10),next[2],old[0]===0?-1:(q+next[2])%10,true];
    if(q<0||q>18||(!old[4]&&q===0)||next[2]<0||next[2]>1||Math.floor((q+next[2])/10)!==old[2]||JSON.stringify(want)!==JSON.stringify(next))throw Error("transition");
    const emit=old[0]===0?(q+old[1])%10+(q+next[2])%10:(q+old[1])%10+Math.max(0,old[3]);if(emit!==out)throw Error("emission");
   }
  }
 }
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 if(!eq(data.prefix.states.at(-1),data.loop.states[0])||!eq(data.loop.states[0],data.loop.states.at(-1))||!eq(data.loop.states[0],data.suffix.states[0]))throw Error("gluing");
 if(!eq(data.prefix.states[0],data.growth.map(h=>[h,0,h,h===0?-1:1,false])))throw Error("initial");
 let middle=[],end=data.suffix.states.at(-1);for(let j=10;j>=0;j--){const s=end[j],ds=[];let c=s[1];for(const q of middle){ds.push((q+c)%10);c=Math.floor((q+c)/10);}if(c!==s[2])throw Error("centre carry");if(s[0]===1)ds.push(Math.max(0,s[3]));middle=ds.map((x,i)=>x+ds[ds.length-1-i]);}
 if(!eq(middle,data.currentCentre))throw Error("centre output");return{columns,rows,transitions:rows,emissions:rows,centre:middle,complete:true};
}
