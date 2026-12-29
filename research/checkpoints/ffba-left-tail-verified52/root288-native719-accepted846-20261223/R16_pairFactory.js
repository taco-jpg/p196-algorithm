function createClosingTailPredicates(exactTerminalPrefix) {
  "use strict";
  // Inject the unchanged checker from Git b272a41cf15e1ef4c6490f697f9558af5a630087.
  // EndpointRow is [word, sourcePort, imagePort], in the Lean tuple order.
  // The execution domain is bounded coefficient words (0..18) and bit ports.
  // Out-of-domain input raises an error; it is never classified as impossible.
  if (typeof exactTerminalPrefix !== "function") {
    throw new TypeError("exactTerminalPrefix must be the pinned checker function");
  }

  function requireWord(word, label) {
    if (!Array.isArray(word)) throw new TypeError(label + " must be an array");
    for (const coefficient of word) {
      if (!Number.isInteger(coefficient) || coefficient < 0 || coefficient > 18) {
        throw new RangeError(label + " requires coefficients in 0..18");
      }
    }
  }

  function requireRow(row, label) {
    if (!Array.isArray(row) || row.length !== 3) {
      throw new TypeError(label + " must be [word, sourcePort, imagePort]");
    }
    requireWord(row[0], label + ".word");
    if ((row[1] !== 0 && row[1] !== 1) || (row[2] !== 0 && row[2] !== 1)) {
      throw new RangeError(label + " requires bit endpoints");
    }
  }

  function exitCarry(word, inlet) {
    let carry = inlet;
    for (const coefficient of word) {
      carry = Math.floor((coefficient + carry) / 10);
    }
    return carry;
  }

  function digits(word, inlet) {
    let carry = inlet;
    const output = [];
    for (const coefficient of word) {
      const sum = coefficient + carry;
      output.push(sum % 10);
      carry = Math.floor(sum / 10);
    }
    return output;
  }

  function zipWithAdd(left, right) {
    const length = Math.min(left.length, right.length);
    const output = [];
    for (let index = 0; index < length; index++) {
      output.push(left[index] + right[index]);
    }
    return output;
  }

  function aligned(word, lowInlet, highInlet) {
    return zipWithAdd(
      digits(word, lowInlet),
      digits(word.slice().reverse(), highInlet).reverse()
    );
  }

  function paddedScan(word, lowInlet, highInlet, leftPad, rightPad) {
    return zipWithAdd(
      digits(word, lowInlet).concat([rightPad + exitCarry(word, lowInlet)]),
      [leftPad].concat(digits(word.slice().reverse(), highInlet).reverse())
    );
  }

  function equalWords(left, right) {
    if (left.length !== right.length) return false;
    for (let index = 0; index < left.length; index++) {
      if (left[index] !== right[index]) return false;
    }
    return true;
  }

  function allowedHead(word) {
    const head = word.length === 0 ? 0 : word[0];
    return head === 4 || head === 8 || head === 9;
  }

  function completeMap(M) {
    requireWord(M, "M");
    const A = aligned(M, 0, 1);
    return paddedScan(A, 1, 0, 3 + exitCarry(A.slice().reverse(), 0), 2);
  }

  function shortPossible(Y, row) {
    requireWord(Y, "Y");
    requireRow(row, "short row");
    const M = row[0];
    return M.length === 9 &&
      row[1] === 1 &&
      row[2] === 0 &&
      exitCarry(M, 0) === 1 &&
      exitCarry(M.slice().reverse(), 1) === 0 &&
      allowedHead(M) &&
      equalWords(completeMap(M), Y);
  }

  function longPossible(row) {
    requireRow(row, "long row");
    return row[0].length === 10 &&
      allowedHead(row[0]) &&
      exactTerminalPrefix(row[0], 1, row[1]) === true;
  }

  function finitePossible(oneRow, shortRows, longRows) {
    requireRow(oneRow, "Q1 row");
    if (!Array.isArray(shortRows) || !Array.isArray(longRows)) {
      throw new TypeError("finite covers must be arrays of endpoint rows");
    }
    return ((oneRow[1] === 0 && oneRow[2] === 0) &&
        shortRows.some(row => shortPossible(oneRow[0], row))) ||
      longRows.some(row => longPossible(row));
  }

  return Object.freeze({ shortPossible, longPossible, finitePossible, completeMap, exitCarry, aligned });
}
