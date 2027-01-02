const rev=n=>BigInt([...String(n)].reverse().join("")),f=n=>n+rev(n),ok=b=>{if(!b)throw Error("failed")};
let pairs=0,rows=0;
for(let y=5n;y<=15n;y++)for(let gap=6n;gap<=8n;gap++){
 const Y=10n**y,h=y+gap,T=10n**h,R=T/10n,M=T*T-1n,N=(A,B)=>M*(A*(T*T+1n)-B*R),Q=l=>M*(T*T-l*T+1n);
 const st=[[10n*Y-1n,200n*Y-20n],[11n*Y,220n*Y-11n],[11n*Y+99n,1320n*Y+869n],[22n*Y+88n,2640n*Y+638n],[44n*Y+66n,5280n*Y+176n],[88n*Y+22n,9570n*Y-649n],[176n*Y-66n,19030n*Y-308n],[836n*Y+363n,99330n*Y+7601n]];
 let ns=st.map(([A,B])=>N(A,B));
 for(let i=0;i<8;i++){ok(ns[i]!==rev(ns[i])&&String(ns[i]).length===Number(4n*h+y+BigInt(i===0?1:i<=5?2:3)));rows++;if(i<7)ok(f(ns[i])===ns[i+1]);}
 const p=22n*Y*Q(12n),q=(12n*Y-1n)*Q(21n),d=N(22n*Y-22n,440n*Y-484n),w=N(150n*Y+414n,3000n*Y+7631n);
 for(const [n,j] of [[p,3],[q,3],[d,4],[w,7]]){ok(n!==rev(n)&&f(n)===ns[j]&&String(n).length===String(ns[j-1]).length);rows++;pairs++;}
}
console.log("PASS "+pairs+" same-next pairs; "+rows+" safe rows");
