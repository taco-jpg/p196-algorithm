// Independent small-width diagnostic. Run with Node.js.
function audit(){
  function normalized(q) {
    let c=[0],d=[];
    for(let x of q){let v=x+c.at(-1);d.push(v%10);c.push(Math.floor(v/10))}
    if(c.at(-1))d.push(1);
    return [d.map((x,i)=>x+d[d.length-1-i]),c]
  }
  function check(x){if(!x)throw Error('identity failure')}
  let out=[];
  for(let L=1;L<=7;L++){
    let flat=new Map(),k=L>>1,total=0,growing=0,nines=0,repeated=0,rows=0;
    function visit(p){
      if(p.length<k){for(let x=p.length?0:1;x<=18;x++)visit(p.concat(x));return}
      for(let m=k?0:2;m<=(L%2?18:0);m+=2){
        let q=p.concat(L%2?[m]:[],p.slice().reverse()),[y,b]=normalized(q);total++;
        let alt=q[0]==18&&q.every((x,i)=>i%2?(x==0||x==9):(x==9||x==18))&&q.every((x,i)=>i==0||x!=9||q[i-1]!=9);
        let nine=y.length==L+1&&y.every(x=>x==9);
        check(alt==nine);if(nine)nines++;
        if(y.length==L+1){
          growing++;
          let A=y[0]+1;
          for(let i=0;i<L;i++){
            if(i>0)A=y[i]+2-(A==0?11:A==11?0:A);
            check(A>=0&&A<=11&&q[i]==A+10*b[i+1]-1-b[L-i]);
          }
          if(q[0]>=10&&q.every(x=>x!=9)&&y[0]<=4&&y.slice(1,-1).every(x=>x>=10&&x<=13)){
            rows++;let [w]=normalized(y);check(w.length==L+1&&w.every(x=>x<=9))
          }
        }else{
          let key=y.join(',');
          if(flat.has(key)){
            repeated++;
            let n=y.map((x,i)=>x==9?i:-1).filter(i=>i>=0);
            check(n.some(i=>n.some(j=>i<j&&i%2==j%2)));
            if(L%2==0)check(n.filter(i=>i<k).length>=2);
          }
          flat.set(key,true);
        }
      }
    }
    visit([]);out.push({L,total,growing,nines,rows,repeated})
  }
  return out
}
console.log(JSON.stringify(audit(), null, 2));
