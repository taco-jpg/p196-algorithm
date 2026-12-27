function checkHead15ScalarRows(){
 const growing=[],head=[],second=[],third=[];
 for(let N=0;N<=18;N++){
  const low=Math.floor(N/10);
  if(15+10*low===N+1)growing.push({N,low});
  for(let high=0;high<=1;high++){
   if(Math.floor((N+high)/10)===0&&15+10*low===2*N+high)head.push({N,low,high});
   for(const out of [2,11])if(Math.floor((N+high)/10)===1&&out+10*(low+1)===2*N+high)second.push({N,low,high,out});
   const low3=Math.floor((N+1)/10);
   for(const [highBefore,out] of [[0,15],[1,6],[1,15]])if(highBefore===Math.floor((N+high)/10)&&out+10*(low3+highBefore)===2*N+1+high)third.push({N,low:low3,high,highBefore,out});
  }
 }
 const expected={growing:[],head:[{N:7,low:0,high:1}],second:[{N:11,low:1,high:0,out:2},{N:15,low:1,high:1,out:11}],third:[{N:7,low:0,high:0,highBefore:0,out:15},{N:12,low:1,high:1,highBefore:1,out:6},{N:17,low:1,high:0,highBefore:1,out:15}]};
 const actual={growing,head,second,third};
 return {domain:"N in0..18; reflected bit0..1; low carry is the exact required quotient. Only four scalar lemma premises, no word-tree census.",actual,expected,all_exact:JSON.stringify(actual)===JSON.stringify(expected)};
}