function constructStartSeparated21(data,positives){
 const transitions=data.transitions.map(row=>row.map(x=>x===0?20:x));
 transitions.push(data.transitions[0].map(x=>x===0?20:x));
 transitions[20][7]=4;
 for(const [a,q]of[[12,14],[14,6],[5,1]])transitions[a][q]=20;
 const terminals=Array.from({length:21},()=>Array(11).fill(false)),positiveRuns=[];
 for(let i=0;i<positives.length;i++){const w=positives[i];let state=0;const path=[0];for(const q of w.pairs){state=transitions[state][q];path.push(state);}const slot=w.center===null?0:w.center/2+1;terminals[state][slot]=true;positiveRuns.push({time:i,word:w,state,slot,path});}
 const mutations=[];for(let a=0;a<20;a++)for(let q=0;q<19;q++)if(transitions[a][q]!==data.transitions[a][q])mutations.push({state:a,symbol:q,before:data.transitions[a][q],after:transitions[a][q]});
 return{states:21,transitions,terminals,positiveRuns,mutations,label:"Start-separated state20; all24 old return-to-zero edges rerouted to20; new row copies old0 except symbol7->4; three additional incoming-to13 cells rerouted to20; finals minimally include retained actual times0..19."};
}