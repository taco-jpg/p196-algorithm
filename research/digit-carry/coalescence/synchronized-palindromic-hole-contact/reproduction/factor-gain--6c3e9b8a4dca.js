const s=2,Q=10n**BigInt(s),R=Q*Q,K=(R-Q)/2n,M=8n*K+5n,W=2n*BigInt(s)*M,rev=n=>BigInt([...String(n)].reverse().join(""));
const P=(Q**6n+Q**(8n*K+11n))*(Q**(8n*K)-1n)/(Q**8n-1n),X=10n**W-1n,N=(Q+1n)*(X-(Q-1n)*P),Y=N+rev(N),Z=Y+rev(Y);
if(N%(R-1n)||N%(R*R-1n)===0n||Y%(R*R-1n)||Z%(R*R-1n)===0n||N===rev(N)||Y===rev(Y)||Z===rev(Z)||Y!==11n*Q*X-11n*(R-1n)*P||Z!==11n*(Q+9n)*X-110n*(R-1n)*P)throw Error("factor gain check failed"); console.log({s,reflectedPairs:String(K),W:String(W),gain:true,immediateLoss:true,safe:true});
