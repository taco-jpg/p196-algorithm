function runEarlier31Comparison(checkerRaw,inputRaw) {
"use strict";
const I=JSON.parse(inputRaw);
const {H,U}=new Function(I.utility+"return {H,U};")();
if(H.textPin(checkerRaw).git_blob!=="d53bee6f86a1f986c60dff62ee1e82bf9e204046")throw Error("checker pin");
if(H.textPin(inputRaw).git_blob!=="e9f13143aa250040aa875ab8799469e0afffe508")throw Error("input pin");
const review=new Function(checkerRaw+"return reviewEarlier31;")();
const report=review(I);
return U.json(report);
}
