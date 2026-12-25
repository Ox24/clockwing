type Digit = int[0..=9];

fn decimal(digits: [Digit; 4]) -> int[0..=9999]
    ensures { result == digits[0] * 1000 + digits[1] * 100 + digits[2] * 10 + digits[3] }
{
    return fold d in digits with value: int[0..=9999] = 0 { 10 * value + d };
}

entry decimal sporadic 500us deadline 78us fallback 0;
