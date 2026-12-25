import Peak.measure as peak;
import Travel.measure as travel;

struct Features { peak: u8, travel: u16 }

fn summarize[N in 2..=4](xs: [i8; N]) -> Features
    ensures { result.peak <= 128 }
    ensures { result.travel <= (N - 1) * 255 }
{
    return Features { peak: peak[N](xs), travel: travel[N](xs) };
}

entry summarize[3] every 2ms deadline 200us fallback Features { peak: 0, travel: 0 };
