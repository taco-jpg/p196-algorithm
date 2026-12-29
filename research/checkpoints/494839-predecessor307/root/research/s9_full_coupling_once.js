const fs=require('fs'),path=require('path');
const root=__dirname,guard=path.join(root,'S9_FULL_COUPLING_ENTERED.json'),output=path.join(root,'S9_FULL_COUPLING_RESULT.json');
if(fs.existsSync(guard)||fs.existsSync(output))throw Error('This original calculation cannot be replayed.');
fs.writeFileSync(guard,JSON.stringify({status:'ENTERED',new_cells:1824})+'\n');
const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
function norm(q,c){const out=[];for(const x of q){out.push((x+c)%10);c=Math.floor((x+c)/10);}return [out,c];}
function leftLow(t,j){const r=leftRows[t%8];return norm(r.slice(0,j%20),norm([...r,...r],0)[1])[1];}
function leftHigh(t,j){const r=leftRows[t%8],v=[...r].reverse();return norm(r.slice(j%20).reverse(),norm([...v,...v],0)[1])[1];}
function leftHighDigit(t,j){return(leftRows[t%8][j%20]+leftHigh(t,j+1))%10;}
function step(t,q,c){const k=Math.floor((t+3)/4),lo=norm(q,leftLow(t,k))[0],hi=norm([...q].reverse(),c)[0].reverse();return q.map((_,i)=>lo[i]+(t%2?hi[i]:(i?hi[i-1]:leftHighDigit(t,k+19)))).slice(t%4===0?1:0);}

const pairs=[[5,1],[6,0],[7,1],[8,0],[10,1],[11,0],[12,1],[13,0],[13,1],[15,0],[15,1]];
function restrictions(v,c,u,a){return (v!==6||(u<=7&&(u!==3||a===0)&&(u!==4||a===1)))&&(!(v===7||v===12)||([11,12,13,14,16,17,18].includes(u)&&(u!==11||a===1)&&(u!==14||a===0)))&&(v!==10||((u!==14||a===1)&&(u!==18||a===0)))&&(!(v===13&&c===0)||(u>=1&&u<=9&&(u!==4||a===0)&&(u!==5||a===1)))&&(!(v===13&&c===1)||((u===9&&a===1)||u===10||(u===14&&a===1)||(u===15&&a===0)))&&(!(v===15&&c===0&&u===8)||a===0);}
function incoming(v,u,e){return v===3?(u<=6||(u>=10&&u<=15))&&(![6,15].includes(u)||e===0):((u>=2&&u<=9)||(u>=11&&u<=18))&&(![2,11].includes(u)||e===1);}
const rows=[],selected=new Map();let evaluated=0;
for(const v of [3,7])for(let z=0;z<19;z++)for(let j=0;j<3;j++)for(let beta=0;beta<2;beta++)for(let gamma=0;gamma<2;gamma++)for(let b58=0;b58<2;b58++)for(let c59=0;c59<2;c59++){
 evaluated++;
 const r=4+5*j,alpha=1-Math.floor((z+1)/10),a55=Math.floor((r+alpha)/10),u=(z+1)%10+(z+a55)%10,low55=Math.floor((r+Math.floor((z+1)/10))/10);
 const x=u%10+v+Math.floor((u+beta)/10),k=(9+Math.floor(u/10))%10+(u+beta)%10,e=Math.floor((k+gamma)/10);
 if(!incoming(v,u,e))continue;
 if((u<=9&&beta===1&&gamma!==0)||(u>=10&&beta===0&&gamma!==1)||(low55===0&&alpha===1&&beta===1&&gamma!==0)||(low55===1&&alpha===0&&beta===0&&gamma!==1))continue;
 const q57=[8,9,5,10+v,x,k],q58=step(57,q57,gamma).slice(0,6),q59=step(58,q58,b58).slice(0,6),h59=Math.floor((q59[5]+c59)/10);
 if(!pairs.some(a=>a[0]===q59[4]&&a[1]===h59)||!restrictions(q59[4],h59,q59[5],c59))continue;
 rows.push({v,z,j,r,alpha,u,beta,gamma,b58,c59,low55,x,k,e,q57,q58,q59,h59});selected.set([v,u,beta,gamma].join(','),[v,u,beta,gamma]);
}
const selection=[...selected.values()].sort((a,b)=>{for(let i=0;i<4;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
const result={status:'COMPUTATIONAL_ONLY',evaluated,retained:rows.length,selection,rows,premises:'SAME55 S9 source_nine parametrization; accepted incoming bounds; all four accepted moving56 S9 ports; SAME57 gamma passed into full forward59 Pairs and Restrictions.'};
fs.writeFileSync(output,JSON.stringify(result,null,2)+'\n');console.log(JSON.stringify({evaluated,retained:rows.length,selection}));
