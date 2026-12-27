import { check } from "./check_review.mjs";
export function reproduce(input,texts,hashText) {
  for (const ref of input.references) {
    const pin=hashText(texts[ref.key]);
    if (pin.bytes!==ref.bytes||pin.sha256!==ref.sha256||pin.git_blob!==ref.git_blob) throw new Error("Reference mismatch: "+ref.key);
  }
  return check(input.review,texts,hashText);
}
