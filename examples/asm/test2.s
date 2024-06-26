#@ use int.Int
#@ use mach.asm.X86

    .text
    .globl  isqrt

isqrt:
#@ assume 0 < rdi < i32_max
        xorq    %rax, %rax      # c dans %rax (car return c à la fin)
        movq    $1,  %rcx       # s dans %rcx (caller-save)
        jmp     T1
L1:     incq    %rax
        leaq    1(%rcx, %rax, 2), %rcx
T1:
#@ invariant 0 <= rax
#@ invariant rax * rax <= rdi < i32_max
#@ invariant rcx = (rax + 1) * (rax + 1)
        cmpq    %rdi, %rcx      # s <= n ?
        jle     L1
#@ assert let a = rax in a * a <= rdi < (a+1)*(a+1)
        ret
